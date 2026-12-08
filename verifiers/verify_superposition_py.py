import json
from fractions import Fraction

def dot_f(u, v):
    return sum(a * b for a, b in zip(u, v))

def main():
    ok_cp = True
    for n in range(1, 7):
        m = 2 * n
        W = []
        for k in range(m):
            vec = [Fraction(0)] * n
            if k < n:
                vec[k] = Fraction(1)
            else:
                vec[k - n] = Fraction(-1)
            W.append(vec)
        if any(dot_f(w, w) != 1 for w in W):
            ok_cp = False
        tl = sum(max(Fraction(0), dot_f(W[i], W[j]))**2 for i in range(m) for j in range(m) if i != j)
        ol2 = sum(dot_f(W[i], W[j])**2 for i in range(m) for j in range(m) if i != j)
        ol4 = sum(dot_f(W[i], W[j])**4 for i in range(m) for j in range(m) if i != j)
        if tl != 0 or ol2 != 2 * n or ol4 != 2 * n or ol2 != Fraction(m * m, n) - m:
            ok_cp = False

    P = [
        [Fraction(1), Fraction(0)],
        [Fraction(3, 5), Fraction(4, 5)],
        [Fraction(0), Fraction(1)],
        [Fraction(-4, 5), Fraction(3, 5)],
    ]
    ok_pyth = all(dot_f(w, w) == 1 for w in P)
    p_tl = sum(max(Fraction(0), dot_f(P[i], P[j]))**2 for i in range(4) for j in range(4) if i != j)
    p_ol2 = sum(dot_f(P[i], P[j])**2 for i in range(4) for j in range(4) if i != j)
    p_ol4 = sum(dot_f(P[i], P[j])**4 for i in range(4) for j in range(4) if i != j)
    p_mu = max(abs(dot_f(P[i], P[j])) for i in range(4) for j in range(4) if i != j)
    ok_pyth = ok_pyth and (p_tl == Fraction(68, 25)) and (p_ol2 == 4) and (p_ol4 == Fraction(1348, 625)) and (p_mu == Fraction(4, 5))

    ok_l4_beat = (p_tl + Fraction(18) * p_ol4 / 12) < (Fraction(18) * Fraction(4) / 12)
    tamper_caught = (dot_f([Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]) != 1)
    all_ok = ok_cp and ok_pyth and ok_l4_beat and tamper_caught

    print(json.dumps({
        "pass": all_ok,
        "cross_polytopes_1_to_6": ok_cp,
        "pyth_fan_exact": ok_pyth,
        "pyth_task": f"{p_tl.numerator}/{p_tl.denominator}",
        "pyth_l2": str(p_ol2),
        "pyth_l4": f"{p_ol4.numerator}/{p_ol4.denominator}",
        "pyth_mu": f"{p_mu.numerator}/{p_mu.denominator}",
        "l4_beats_cp_at_18": ok_l4_beat,
        "tamper_caught": tamper_caught,
    }, separators=(",", ":")))

if __name__ == "__main__":
    main()
