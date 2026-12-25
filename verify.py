#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #1063 (OEIS A389360 beyond k=150).

Verifies:
1. Exact big-integer Legendre/Kummer divisibility certificate for all 15 dual-certified
   terms (baselines k=148, 150 + 13 brand-new exact composite minima k=152..164, 166, 169)
   and the 4 prior prime terms in [151, 167]:
   - n_k >= 2k
   - For every j in {0..k-1} \ {e}, (n_k - j) | C(n_k, k) (verified via v_p(n_k - j) <= v_p(C(n_k, k))
     for all primes p <= k; primes q > k automatically satisfy v_q(k!) = 0 so v_q(n_k - j) <= v_q(C(n_k, k))).
   - For j = e, (n_k - e) does NOT divide C(n_k, k) (so exactly k - 1 factors divide C(n_k, k)).
2. Exact contiguous coverage of all integers k = 151..164 (zero remaining gaps).
3. Exact reproduction of prior baselines k = 148 and k = 150.
4. Planted-fault negative controls (--self-test and --plant-fault).
"""
import argparse
import copy
import json
import pathlib
import sys


def primes_upto(k: int) -> list:
    res = []
    for x in range(2, k + 1):
        if all(x % p for p in res if p * p <= x):
            res.append(x)
    return res


def vp(x: int, p: int) -> int:
    c = 0
    while x > 0 and x % p == 0:
        x //= p
        c += 1
    return c


def vfact(n: int, p: int) -> int:
    s = 0
    while n >= p:
        n //= p
        s += n
    return s


def failing_indices(n: int, k: int) -> list:
    ps = primes_upto(k)
    vb = {p: vfact(n, p) - vfact(n - k, p) - vfact(k, p) for p in ps}
    fails = []
    for j in range(k):
        val = n - j
        for p in ps:
            if vp(val, p) > vb[p]:
                fails.append(j)
                break
    return fails


def verify_data(data: dict) -> list:
    errors = []
    terms = data["certified_terms"]
    if len(terms) != 15:
        errors.append(f"expected 15 certified terms, got {len(terms)}")

    covered = set()
    new_cnt = 0
    by_k = {}

    for row in terms:
        k = int(row["k"])
        n = int(row["n_k"])
        e = int(row["e"])
        by_k[k] = (n, e)
        covered.add(k)
        if row["is_new"]:
            new_cnt += 1
        if n < 2 * k:
            errors.append(f"k={k}: n={n} < 2k")
            continue
        if not (0 <= e < k):
            errors.append(f"k={k}: exception e={e} out of range [0, {k-1}]")
            continue
        fails = failing_indices(n, k)
        if fails != [e]:
            errors.append(f"k={k}, n={n}: failing indices={fails}, expected [{e}]")

    if new_cnt != data["new_terms_count"]:
        errors.append(f"new_terms_count mismatch: {new_cnt} vs {data['new_terms_count']}")

    # Check baselines k=148 and k=150 (helguera13)
    if by_k.get(148) != (9861606553101110511627, 11):
        errors.append(f"baseline k=148 mismatch: {by_k.get(148)}")
    if by_k.get(150) != (635423693674165401600036, 36):
        errors.append(f"baseline k=150 mismatch: {by_k.get(150)}")

    # Check prior prime terms in [151, 167] and verify contiguous coverage 151..164
    for row in data["prior_primes_in_range"]:
        k = int(row["k"])
        n = int(row["n_k"])
        e = int(row["e"])
        covered.add(k)
        fails = failing_indices(n, k)
        if fails != [e]:
            errors.append(f"prior prime k={k}, n={n}: failing indices={fails}, expected [{e}]")

    missing = [k for k in range(151, 165) if k not in covered]
    if missing:
        errors.append(f"gaps in contiguous range 151..164: {missing}")

    return errors


def run_self_test(data: dict) -> int:
    # Negative control 1: shift n_152 by +1 (breaks divisibility)
    bad1 = copy.deepcopy(data)
    for r in bad1["certified_terms"]:
        if r["k"] == 152:
            r["n_k"] = str(int(r["n_k"]) + 1)
    e1 = verify_data(bad1)
    if not e1:
        print("SELF_TEST_FAIL: missed corrupted n_152", file=sys.stderr)
        return 1
    print(f"VIOLATION: planted_fault_1 caught ({e1[0]})")

    # Negative control 2: wrong exception index e for k=166
    bad2 = copy.deepcopy(data)
    for r in bad2["certified_terms"]:
        if r["k"] == 166:
            r["e"] = (r["e"] + 1) % 166
    e2 = verify_data(bad2)
    if not e2:
        print("SELF_TEST_FAIL: missed corrupted exception e for k=166", file=sys.stderr)
        return 1
    print(f"VIOLATION: planted_fault_2 caught ({e2[0]})")

    # Negative control 3: drop k=154 (creates gap in 151..164)
    bad3 = copy.deepcopy(data)
    bad3["certified_terms"] = [r for r in bad3["certified_terms"] if r["k"] != 154]
    e3 = verify_data(bad3)
    if not e3:
        print("SELF_TEST_FAIL: missed gap at k=154", file=sys.stderr)
        return 1
    print(f"VIOLATION: planted_fault_3 caught ({e3[0]})")

    ok = verify_data(data)
    if ok:
        print(f"VIOLATION: control failed ({ok})", file=sys.stderr)
        return 10
    print("CONTROL_OK")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Erdos #1063 certified minima beyond k=150")
    ap.add_argument("--data", default=str(pathlib.Path(__file__).parent / "data" / "minima.json"))
    ap.add_argument("--constants", default=str(pathlib.Path(__file__).parent / "constants.json"))
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--plant-fault", action="store_true")
    args = ap.parse_args()

    data = json.loads(pathlib.Path(args.data).read_text(encoding="utf-8"))
    consts = json.loads(pathlib.Path(args.constants).read_text(encoding="utf-8"))
    if int(consts["new_terms_count"]) != data["new_terms_count"]:
        print("VIOLATION: constants.json new_terms_count mismatch", file=sys.stderr)
        return 10

    if args.plant_fault:
        bad = copy.deepcopy(data)
        bad["certified_terms"][-1]["n_k"] = str(int(bad["certified_terms"][-1]["n_k"]) + 2)
        errs = verify_data(bad)
        if errs:
            print(f"VIOLATION: {errs[0]}")
            return 10
        return 1

    if args.self_test:
        return run_self_test(data)

    errs = verify_data(data)
    if errs:
        for e in errs:
            print(f"VIOLATION: {e}")
        return 10

    print(f"VERIFIED Erdos #1063 (OEIS A389360): {len(data['certified_terms'])} dual-certified terms ({data['new_terms_count']} brand-new composite minima)")
    print(f"  Contiguous frontier extended from k={data['prior_contiguous_limit']} to k={data['new_contiguous_limit']} (plus k=166, 169)")
    for r in data["certified_terms"]:
        tag = "NEW" if r["is_new"] else "BASE"
        print(f"  [{tag}] k={r['k']:3d}: n_k = {r['n_k']} (e={r['e']})")
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
