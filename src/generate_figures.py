#!/usr/bin/env python3
"""
Generate 3 crisp, publication-grade vector PDF figures for the A4 manuscript.
"""

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import json
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.8,
    "pdf.fonttype": 42,
})

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(REPO, "paper")
os.makedirs(OUT_DIR, exist_ok=True)


def mgf_soft_tails(D, L, R2):
    u = R2 - 1.0
    s = math.sqrt(1.0 + 2.0 * u)
    best_t1, best_t2 = 1e9, 1e9
    for mult in [0.75, 0.85, 0.92, 0.96, 1.0, 1.04]:
        th = mult * (s - 1.0) / (2.0 * L * s)
        if th <= 0 or 2.0 * th * L >= 0.999:
            continue
        expo = -th * D * u + (th * th * L * D) / (1.0 - 2.0 * th * L)
        if expo > 50:
            continue
        ev = math.exp(expo)
        best_t1 = min(best_t1, ev / (math.e * D * th))
        best_t2 = min(best_t2, 4.0 * ev / (math.e * math.e * D * D * th * th))
    return best_t1, best_t2


def best_thm1_curve(d_list):
    Cs, alphas = [], []
    for d in d_list:
        D = d * d - 1.0
        q_pen = (d + 2.0) / D
        EY2 = (d * d - 4.0) / D
        best_a = 1.0 / d
        step = 0.015 if d <= 15 else (0.004 if d <= 80 else 0.001)
        for k in range(1, 250):
            R2 = 1.0 + k * step
            _, st2 = mgf_soft_tails(D, 1.0, R2)
            if st2 > 0.5:
                continue
            lin_t = math.sqrt(st2) / math.sqrt(R2)
            quad_t = 2.0 * math.sqrt(st2 / (1.0 + 2.0 / D)) * EY2
            for ai in range(30, 90, 2):
                a = ai * 0.01
                den = 1.0 + a * a * R2
                b1 = 2.0 * a / den
                b2 = a * a / den
                tp = b1 * b1 * lin_t + b2 * b2 * quad_t
                gf = b1 * b1 / (d + 1.0) - b2 * b2 * q_pen - tp
                if gf <= 0:
                    continue
                Delta = gf / d
                E1 = max(1.0 / (d * d), (1.0 + b1 * b1 - b2 * b2 * q_pen - tp) / (d * d))
                al = 1.0 / d + (1.0 - 1.0 / d) * Delta / (1.0 - E1 + Delta)
                if al > best_a:
                    best_a = al
        alphas.append(best_a)
        Cs.append((best_a - 1.0 / d) * d * d)
    return np.array(alphas), np.array(Cs)


def best_thm2_curve(d_list):
    cs = []
    for d in d_list:
        D = d * d - 1.0
        mu = (d * d - 4.0) / (2.0 * D)
        q_pen = (d * d + 4.0 * d) / D
        best_c = 1.0
        step = 0.08 if d <= 16 else (0.02 if d <= 100 else 0.008)
        for k in range(1, 140):
            R2 = 1.0 + k * step
            t1, t2 = mgf_soft_tails(D, float(d), R2)
            if d * d * math.sqrt(t2) > 4.0:
                continue
            lin_t = (d / math.sqrt(R2)) * math.sqrt(t2)
            loc_t = 2.0 * d * t1
            quad_t = 2.0 * d * d * math.sqrt(t2) * math.sqrt(1.0 + 2.0 * d / D)
            for ai in range(25, 85, 2):
                a = ai * 0.01
                den = 1.0 + a * a * R2
                b1 = 2.0 * a / den
                b2 = a * a / den
                if b2 * mu * (1.0 - b2 * mu) - b1 * b1 / D < 0:
                    continue
                tp = b1 * b1 * lin_t + b2 * loc_t + b2 * b2 * quad_t
                c0 = (1.0 - b2 * mu) ** 2 + b1 * b1 / D - b2 * b2 * q_pen - tp
                if c0 < 0:
                    continue
                c1 = 1.0 + b1 * b1 - b2 * b2 * (mu * mu + q_pen) - tp
                c_1l = d * (1.0 - b2 * mu - b2 * d * t1)
                best_c = max(best_c, min(c1, c_1l))
        cs.append(best_c)
    return np.array(cs)


# ---------------------------------------------------------------------------
# Figure 1: Theorem 1 — Quantum Max-d-Cut Scaling Breakthrough (1/d^3 -> 1/d^2)
# ---------------------------------------------------------------------------
d_grid = [3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 32, 48, 64, 100, 150, 250, 500]
alphas1, Cs1 = best_thm1_curve(d_grid)
d_arr = np.array(d_grid, dtype=float)
# Mission #10 (ARR-2026-71JWR68PWD9XCSRJ) scaling: 1/d + 1/(7 d^3) universal, ~ 1/d + (1-o(1))/d^3 asympt
m10_asymp_C = 1.0 / d_arr  # d^2 * (1/d^3) = 1/d -> 0
m10_univ_C = 1.0 / (7.0 * d_arr)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

ax1.semilogx(d_arr, Cs1, color="#0B4F6C", marker="o", markersize=3.8, label=r"This work (MGF, exact-$\mathbb{Q}$)")
ax1.scatter([3, 5, 7], [0.1545, 0.2733, 0.3563], color="#D95D39", marker="D", s=34, zorder=5,
            label=r"Exact $\chi^2_D$ odd-$d$ ($d=3,5,7$)")
ax1.semilogx(d_arr, m10_asymp_C, color="#6C757D", linestyle="--", label=r"Prior $1/d + (1-o(1))/d^3$ ceiling")
ax1.axhline(0.80, color="#1B998B", linestyle=":", linewidth=1.4, label=r"Asymptotic limit $4/5 = 0.80$")
ax1.axhline(0.50, color="#5C4D7D", linestyle="-.", linewidth=1.1, alpha=0.8, label=r"Lean universal $1/2$ ($d \geq 17$)")
ax1.axhline(0.125, color="#8D99AE", linestyle=":", linewidth=1.1, alpha=0.9, label=r"Lean universal $1/8$ ($d \geq 3$)")
ax1.set_xlabel(r"Local qudit dimension $d$ (log scale)")
ax1.set_ylabel(r"Scaled gain $C_d = d^2(\alpha_{\mathrm{EPR}}(d) - 1/d)$")
ax1.set_title(r"(a) Breaking $O(1/d)$ Decay to $C_d \to 4/5$")
ax1.set_ylim(-0.02, 0.88)
ax1.grid(True, which="both", alpha=0.25)
ax1.legend(loc="center right", frameon=True, framealpha=0.92)

ax2.loglog(d_arr, alphas1 - 1.0 / d_arr, color="#0B4F6C", marker="o", markersize=3.8,
           label=r"This work: $\Theta(1/d^2)$ (slope $-2$)")
ax2.loglog(d_arr, 0.80 / (d_arr ** 2), color="#1B998B", linestyle=":", linewidth=1.4,
           label=r"$(4/5)/d^2$ asymptote")
ax2.loglog(d_arr, 1.0 / (d_arr ** 3), color="#6C757D", linestyle="--",
           label=r"Prior $1/d^3$ asymptote (slope $-3$)")
ax2.loglog(d_arr, 1.0 / (7.0 * d_arr ** 3), color="#ADB5BD", linestyle="-.",
           label=r"Prior universal $1/(7d^3)$")
ax2.set_xlabel(r"Local qudit dimension $d$ (log scale)")
ax2.set_ylabel(r"Excess above matching barrier $\alpha(d) - 1/d$")
ax2.set_title(r"(b) Order-of-Magnitude $\Theta(d)$ Exponent Separation")
ax2.grid(True, which="both", alpha=0.25)
ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig1_qmdc_scaling.pdf"), bbox_inches="tight")
plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 2: Theorem 2 — General Positive-Term Constant-Factor Breakthrough
# ---------------------------------------------------------------------------
cs2 = best_thm2_curve(d_grid)
m10_gen_c = 1.0 + 1.0 / (7.0 * d_arr)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

ax1.semilogx(d_arr, cs2, color="#1D3557", marker="s", markersize=3.8,
             label=r"This work: single product state $\mathcal{R}_{\mathrm{sq}}$")
ax1.semilogx(d_arr, m10_gen_c, color="#6C757D", linestyle="--",
             label=r"Prior $1/d^2 + 1/(7d^3)$ ($c \to 1$)")
ax1.axhline(37.0 / 21.0, color="#E63946", linestyle=":", linewidth=1.5,
            label=r"Asymptotic limit $37/21 \approx 1.7619$")
ax1.axhline(1.25, color="#457B9D", linestyle="-.", linewidth=1.1,
            label=r"Lean universal $5/4$ ($d \geq 30$)")
ax1.axhline(1.10, color="#2A9D8F", linestyle=":", linewidth=1.2,
            label=r"Lean universal $11/10$ ($d \geq 3$)")
ax1.axhline(1.00, color="#000000", linestyle="-", linewidth=0.8, alpha=0.5, label=r"Trivial baseline $1/d^2$ ($c=1$)")
ax1.set_xlabel(r"Local qudit dimension $d$ (log scale)")
ax1.set_ylabel(r"Multiplicative factor $c(d) = d^2 \alpha_{\mathrm{gen}}(d)$")
ax1.set_title(r"(a) Constant-Factor Breakthrough Above $1/d^2$")
ax1.set_ylim(0.95, 1.85)
ax1.grid(True, which="both", alpha=0.25)
ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

t_grid = np.linspace(0.01, 2.5, 400)
f1 = (4.0 * t_grid - t_grid ** 2) / ((1.0 + t_grid) ** 2)
f2 = 1.0 + (4.0 * t_grid - 1.25 * t_grid ** 2) / ((1.0 + t_grid) ** 2)
ax2.plot(t_grid, f2, color="#1D3557", label=r"Thm 2: $1 + \frac{4t - \frac{5}{4}t^2}{(1+t)^2}$")
ax2.plot(t_grid, f1, color="#0B4F6C", linestyle="--", label=r"Thm 1: $\frac{4t - t^2}{(1+t)^2}$")
ax2.scatter([8.0 / 13.0], [37.0 / 21.0], color="#E63946", s=45, zorder=5,
            label=r"Exact max $37/21$ at $t=8/13$")
ax2.scatter([2.0 / 3.0], [4.0 / 5.0], color="#1B998B", s=45, zorder=5,
            label=r"Exact max $4/5$ at $t=2/3$")
ax2.set_xlabel(r"Squared coupling parameter $t = \alpha^2$")
ax2.set_ylabel(r"Asymptotic gain / constant factor")
ax2.set_title(r"(b) Exact SOS-Certified Asymptotic Profiles")
ax2.set_ylim(0.0, 1.92)
ax2.grid(True, alpha=0.25)
ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig2_general_constant_factor.pdf"), bbox_inches="tight")
plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 3: Theorem 3 — Exact Sharpness (SDP O_J O_I) & Partial-Transpose Separation (Phys O_J)
# ---------------------------------------------------------------------------
d_even = np.arange(2, 42, 2, dtype=float)
d_all = np.arange(2, 42, 1, dtype=float)
floor_scaled = d_all * (d_all + 2.0) / (d_all ** 2 - 1.0)
symp_sdp_scaled = d_even * (d_even ** 2 - 4.0) / ((d_even - 1.0) * (d_even ** 2 - 1.0))
symp_phys_scaled = d_even * (d_even ** 2 - 4.0) / ((d_even ** 2 - 1.0) ** 2)

fig, ax = plt.subplots(figsize=(6.8, 3.6))
ax.plot(d_all, floor_scaled, color="#0B4F6C", label=r"Universal Isserlis--SWAP bound: $\frac{d(d+2)}{d^2-1} = 1 + \frac{2}{d} + O(d^{-2})$")
ax.plot(d_even, symp_sdp_scaled, color="#D95D39", marker="o", markersize=4.0, linestyle="-",
        label=r"$\mathrm{SDP}_{\mathrm{Gram}}$ witness $O_J O_{I_d}$ (partial transpose): $\frac{d(d^2-4)}{(d-1)(d^2-1)} \to 1$")
ax.plot(d_even, symp_phys_scaled, color="#2A9D8F", marker="s", markersize=3.8, linestyle="--",
        label=r"Physical symplectic singlet $|\Phi_J\rangle$ ($O_J$): $\frac{d(d^2-4)}{(d^2-1)^2} = O(1/d)$")
ax.axhline(1.0, color="#5C4D7D", linestyle=":", linewidth=1.3, label=r"Leading-order SDP sharpness limit $1$ (floor $-1/d$)")
ax.fill_between(d_even, symp_sdp_scaled, d_even * (d_even + 2.0) / (d_even ** 2 - 1.0),
                color="#E9C46A", alpha=0.28, label=r"Second-order SDP gap $\frac{d(d+2)}{(d-1)(d^2-1)} = O(1/d)$")
ax.set_xlabel(r"Local qudit dimension $d$")
ax.set_ylabel(r"Scaled negative quadratic residue $-d \cdot q_{\mathrm{conn}}(I_d/d, M)$")
ax.set_title(r"SDP Sharpness of Isserlis--SWAP Floor and Partial-Transpose Separation")
ax.set_xlim(1.8, 41)
ax.set_ylim(-0.08, 2.8)
ax.grid(True, alpha=0.25)
ax.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.6)

plt.tight_layout()
plt.savefig(os.path.join(OUT_DIR, "fig3_symplectic_sharpness.pdf"), bbox_inches="tight")
plt.close(fig)

print("GENERATED 3 VECTOR PDF FIGURES IN:", OUT_DIR)
