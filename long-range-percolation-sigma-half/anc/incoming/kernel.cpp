// Integer kernels for the 13-site certificate. The Python driver supplies
// probability intervals, table coefficients and the test vector.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
constexpr int b = 13, full = (1 << b) - 1;
constexpr int bits = 62;
constexpr u64 Q = u64(1) << bits;
constexpr u64 scale = 100000000;

static void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or arithmetic range");
}
static u64 read(u64 limit = Q) {
    u64 n;
    check(bool(std::cin >> n) && n <= limit);
    return n;
}
static std::string decimal(u128 n) {
    if (n < 10) return std::to_string(unsigned(n));
    return decimal(n / 10) + char('0' + n % 10);
}
static u64 mul_up(u64 a, u64 c) {
    // a,c <= Q, so the product fits in 128 bits and the result is <= Q.
    return u64((u128(a) * c + Q - 1) >> bits);
}
static void add(u128 &sum, u128 term) {
    sum += term;
    check(sum >= term);
}

namespace partition {
struct Branch { int part; u64 lo, hi; };
std::vector<Branch> branches[full + 1];
u64 damping, base[full + 1], raw[2][full + 1], count;
int parts[b];
u128 mass_lo, mass_hi, mean_lo[2], mean_hi[2], total_lo[3], total_hi[3];
u128 match_hi[full + 1][3];

// Entries are in order 11, 12, 22. Even a sum of b raw weights
// is <= 13 * 10^8, so its square fits in 64 bits.
static void accumulate3(u128 out[3], u64 p, u64 x, u64 y) {
    add(out[0], u128(p) * x * x);
    add(out[1], u128(p) * x * y);
    add(out[2], u128(p) * y * y);
}
static void visit(int rest, int depth, u64 denom, u64 lo, u64 hi) {
    if (rest) {
        for (const Branch &a : branches[rest]) {
            parts[depth] = a.part;
            visit(rest ^ a.part, depth + 1, denom + base[a.part],
                  u64((u128(lo) * a.lo) >> bits), mul_up(hi, a.hi));
        }
        return;
    }
    ++count;
    add(mass_lo, lo);
    add(mass_hi, hi);
    u64 sum[2] = {};
    for (int i = 0; i < depth; ++i) {
        int s = parts[i];
        u64 x = std::max<u64>(1, scale * raw[0][s] / denom);
        u64 y = std::max<u64>(1, scale * raw[1][s] / denom);
        sum[0] += x;
        sum[1] += y;
        accumulate3(match_hi[s], hi, x, y);
    }
    for (int i = 0; i < 2; ++i) {
        add(mean_lo[i], u128(lo) * sum[i]);
        add(mean_hi[i], u128(hi) * sum[i]);
    }
    accumulate3(total_lo, lo, sum[0], sum[1]);
    accumulate3(total_hi, hi, sum[0], sum[1]);
}

void run() {
    damping = read(1000000000);
    check(damping >= scale);
    for (int m = 1; m <= full; ++m) {
        base[m] = read(scale);
        raw[0][m] = read(scale);
        raw[1][m] = read(scale);
        // All submasks containing the least site, in descending order.
        for (int s = m; s; s = (s - 1) & m) if (s & (m & -m)) {
            check(read(full) == u64(s));
            u64 lo = read(), hi = read();
            check(lo <= hi && hi <= lo + 1);
            branches[m].push_back({s, lo, hi});
        }
    }
    visit(full, 0, damping, Q, Q);
    check(mass_lo <= Q && Q <= mass_hi && count == 27644437);
    std::cout << count << ' ' << decimal(mass_lo) << ' ' << decimal(mass_hi) << '\n';
    for (int i = 0; i < 2; ++i)
        std::cout << decimal(mean_lo[i]) << ' ' << decimal(mean_hi[i]) << '\n';
    for (int i = 0; i < 3; ++i)
        std::cout << decimal(total_lo[i]) << ' ' << decimal(total_hi[i]) << '\n';
    for (int s = 1; s <= full; ++s)
        std::cout << decimal(match_hi[s][0]) << ' ' << decimal(match_hi[s][1])
                  << ' ' << decimal(match_hi[s][2]) << '\n';
}
}

namespace bridge {
// All jump probabilities squared are supplied rounded up on grid 2^-48.
// miss, closed and weight use grid 2^-62. Thus rows use grid 2^-110.
u64 weight[2][full + 1], miss[full + 1], column[b];
u128 row[full + 1];
void run() {
    int head = int(read(256));
    check(head > 1);
    for (int u = 1; u <= full; ++u) {
        weight[0][u] = read();
        weight[1][u] = read();
    }
    for (int r = 1; r <= head; ++r) {
        u64 step = read(u64(1) << 48), closed[2*b-1];
        for (auto &q : closed) q = read();
        for (int s = 1; s <= full; ++s) {
            for (int t = 0; t < b; ++t) {
                u64 p = Q;
                for (int z = s; z; z &= z-1)
                    p = mul_up(p, closed[b-1+t-__builtin_ctz(z)]);
                column[t] = p;
            }
            miss[0] = Q;
            for (int u = 1; u <= full; ++u) {
                u64 q = mul_up(miss[u & (u-1)], column[__builtin_ctz(u)]);
                check(q < Q);
                miss[u] = q;
                u128 k = (u128(step) * q + (Q-q) - 1) / (Q-q);
                check(k < (u128(1) << 64));
                add(row[s], k * weight[r > 1][u]);
            }
        }
    }
    for (int s = 1; s <= full; ++s) std::cout << decimal(row[s]) << '\n';
}
}

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    check(argc == 2);
    if (std::string(argv[1]) == "moments") partition::run();
    else if (std::string(argv[1]) == "bridges") bridge::run();
    else check(false);
    std::string extra;
    check(!(std::cin >> extra));
}
