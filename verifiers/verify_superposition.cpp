#include <cstdint>
#include <iostream>
#include <vector>

struct Frac {
    int64_t num, den;
};

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { int64_t t = a % b; a = b; b = t; }
    return a == 0 ? 1 : a;
}

static Frac norm(int64_t n, int64_t d) {
    if (d < 0) { n = -n; d = -d; }
    int64_t g = gcd64(n, d);
    return {n / g, d / g};
}

static Frac add(Frac a, Frac b) { return norm(a.num * b.den + b.num * a.den, a.den * b.den); }
static Frac mul(Frac a, Frac b) { return norm(a.num * b.num, a.den * b.den); }
static Frac powi(Frac a, int e) {
    Frac r{1, 1};
    for (int i = 0; i < e; ++i) r = mul(r, a);
    return r;
}

static Frac dot_vec(const std::vector<Frac>& u, const std::vector<Frac>& v) {
    Frac s{0, 1};
    for (size_t a = 0; a < u.size(); ++a) s = add(s, mul(u[a], v[a]));
    return s;
}

int main() {
    bool ok_cp = true;
    for (int n = 1; n <= 6; ++n) {
        int m = 2 * n;
        std::vector<std::vector<Frac>> W(m, std::vector<Frac>(n, {0, 1}));
        for (int k = 0; k < n; ++k) {
            W[k][k] = {1, 1};
            W[k + n][k] = {-1, 1};
        }
        Frac tl{0, 1}, ol2{0, 1}, ol4{0, 1};
        for (int i = 0; i < m; ++i) {
            if (dot_vec(W[i], W[i]).num != 1 || dot_vec(W[i], W[i]).den != 1) ok_cp = false;
            for (int j = 0; j < m; ++j) {
                if (i == j) continue;
                Frac d = dot_vec(W[i], W[j]);
                if (d.num > 0) tl = add(tl, powi(d, 2));
                ol2 = add(ol2, powi(d, 2));
                ol4 = add(ol4, powi(d, 4));
            }
        }
        if (tl.num != 0 || ol2.num != 2 * n || ol2.den != 1 || ol4.num != 2 * n || ol4.den != 1)
            ok_cp = false;
    }

    std::vector<std::vector<Frac>> P = {
        {{1, 1}, {0, 1}},
        {{3, 5}, {4, 5}},
        {{0, 1}, {1, 1}},
        {{-4, 5}, {3, 5}},
    };
    bool ok_pyth = true;
    Frac p_tl{0, 1}, p_ol2{0, 1}, p_ol4{0, 1};
    int64_t max_abs_num = 0, max_abs_den = 1;
    for (int i = 0; i < 4; ++i) {
        Frac ns = dot_vec(P[i], P[i]);
        if (ns.num != 1 || ns.den != 1) ok_pyth = false;
        for (int j = 0; j < 4; ++j) {
            if (i == j) continue;
            Frac d = dot_vec(P[i], P[j]);
            int64_t an = d.num < 0 ? -d.num : d.num;
            if (an * max_abs_den > max_abs_num * d.den) {
                max_abs_num = an; max_abs_den = d.den;
            }
            if (d.num > 0) p_tl = add(p_tl, powi(d, 2));
            p_ol2 = add(p_ol2, powi(d, 2));
            p_ol4 = add(p_ol4, powi(d, 4));
        }
    }
    if (p_tl.num != 68 || p_tl.den != 25) ok_pyth = false;
    if (p_ol2.num != 4 || p_ol2.den != 1) ok_pyth = false;
    if (p_ol4.num != 1348 || p_ol4.den != 625) ok_pyth = false;
    if (max_abs_num != 4 || max_abs_den != 5) ok_pyth = false;

    Frac pyth_l4_18 = add(p_tl, mul({18, 12}, p_ol4));
    Frac cp2_l4_18  = {6, 1};
    bool ok_l4_beat = (pyth_l4_18.num * cp2_l4_18.den < cp2_l4_18.num * pyth_l4_18.den);

    std::vector<Frac> bad = {{1, 1}, {1, 1}};
    bool tamper_caught = (dot_vec(bad, bad).num != 1 || dot_vec(bad, bad).den != 1);

    bool all_ok = ok_cp && ok_pyth && ok_l4_beat && tamper_caught;
    std::cout << "{\"pass\":" << (all_ok ? "true" : "false")
              << ",\"cross_polytopes_1_to_6\":" << (ok_cp ? "true" : "false")
              << ",\"pyth_fan_exact\":" << (ok_pyth ? "true" : "false")
              << ",\"pyth_task\":\"68/25\""
              << ",\"pyth_l2\":\"4\""
              << ",\"pyth_l4\":\"1348/625\""
              << ",\"pyth_mu\":\"4/5\""
              << ",\"l4_beats_cp_at_18\":" << (ok_l4_beat ? "true" : "false")
              << ",\"tamper_caught\":" << (tamper_caught ? "true" : "false")
              << "}\n";
    return all_ok ? 0 : 1;
}
