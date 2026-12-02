import numpy as np
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D

# Настройка академического стиля графиков
plt.rcParams['font.sans-serif'] = 'DejaVu Sans'
plt.rcParams['axes.unicode_minus'] = False

# Фундаментальные константы V256 / 3HCP (верифицированные в Lean 4)
LAMBDA_LIMIT = 256.0
N_BASE = 250.0
ZETA = LAMBDA_LIMIT / N_BASE          # 1.024
LE_0 = ZETA - 1.0                     # 0.024
QUANTUM_V256 = LAMBDA_LIMIT * ZETA * LE_0  # 6.291456
Z_COORD = 12.0
LN_12 = np.log(Z_COORD)               # ~2.48490665

# ==============================================================================
# ГРАФИК 1: 3D-ВИЗУАЛИЗАЦИЯ 3HCP-ЯЧЕЙКИ И ФАЗЫ ВЫВОРОТА V256 (256 ≡ 0)
# ==============================================================================
def plot_3d_v256_3hcp():
    fig = plt.figure(figsize=(10, 8), dpi=300)
    ax = fig.add_subplot(111, projection='3d')
    ax.set_facecolor('#0b0f19')
    fig.patch.set_facecolor('#0b0f19')

    # 12 вершин 3HCP (кубооктаэдр / гексагональная плотная упаковка)
    r = 1.6
    vertices = []
    # 6 вершин в экваториальной плоскости z = 0
    for k in range(6):
        ang = k * np.pi / 3.0
        vertices.append([r * np.cos(ang), r * np.sin(ang), 0.0])
    # 3 вершины в верхнем слое z > 0
    for k in range(3):
        ang = k * 2.0 * np.pi / 3.0 + np.pi / 6.0
        vertices.append([r * 0.577 * np.cos(ang), r * 0.577 * np.sin(ang), r * 0.816])
    # 3 вершины в нижнем слое z < 0
    for k in range(3):
        ang = k * 2.0 * np.pi / 3.0 + np.pi / 2.0
        vertices.append([r * 0.577 * np.cos(ang), r * 0.577 * np.sin(ang), -r * 0.816])
    vertices = np.array(vertices)

    # Рёбра между ближайшими соседями 3HCP
    for i in range(len(vertices)):
        for j in range(i + 1, len(vertices)):
            dist = np.linalg.norm(vertices[i] - vertices[j])
            if dist < r * 1.15:
                ax.plot([vertices[i, 0], vertices[j, 0]],
                        [vertices[i, 1], vertices[j, 1]],
                        [vertices[i, 2], vertices[j, 2]],
                        color='#fbbf24', alpha=0.28, lw=1.0)

    # Узлы 3HCP
    ax.scatter(vertices[:, 0], vertices[:, 1], vertices[:, 2],
               color='#fbbf24', s=55, edgecolors='white', linewidths=0.8,
               label='12-Neighbor 3HCP Lattice Vertices (Z = 12)')

    # Встречно-направленные спирали (УФ-ветвь K и дуальная ИК-ветвь I_V256(K))
    t = np.linspace(-2.2, 2.2, 1200)
    envelope = np.exp(-0.45 * t**2) * 1.35
    omega = 6.5

    # Красная спираль: прямая дипольная ветвь K
    x1 = envelope * np.cos(omega * t)
    y1 = envelope * np.sin(omega * t)
    z1 = t
    ax.plot(x1, y1, z1, color='#ef4444', lw=1.8, alpha=0.9,
            label='Direct UV Branch K(h) = 1/g²(h)')

    # Зелёная спираль: встречно-обратная антидипольная ветвь I_V256(K) = Δ² / K
    x2 = envelope * np.cos(-omega * t + np.pi)
    y2 = envelope * np.sin(-omega * t + np.pi)
    z2 = t
    ax.plot(x2, y2, z2, color='#10b981', lw=1.8, alpha=0.9,
            label='Dual IR Branch I_V256(K) = 6.291456² / K')

    # Ось симметрии и центральная точка выворота K* = 6.291456 (256 ≡ 0)
    ax.plot([0, 0], [0, 0], [-2.4, 2.4], color='#94a3b8', ls='--', lw=1.0, alpha=0.6)
    ax.scatter([0], [0], [0], color='#38bdf8', s=180, edgecolors='white', linewidths=1.5,
               zorder=10, label='Self-Dual Inversion Point K* = 6.291456 (256 ≡ 0)')

    ax.set_title('3D Geometry of 3HCP Lattice & V256 Inversion Phase (256 ≡ 0)\n'
                 'Author: E. S. Markov | Verified in Lean 4 (24 Modules, 0 sorry)',
                 color='white', fontsize=12, pad=15, fontweight='bold')
    ax.set_xlabel('X (3HCP Spatial)', color='#cbd5e1', fontsize=9)
    ax.set_ylabel('Y (3HCP Spatial)', color='#cbd5e1', fontsize=9)
    ax.set_zlabel('RG Scale Flow (UV ↔ IR)', color='#cbd5e1', fontsize=9)
    ax.tick_params(colors='#94a3b8', labelsize=8)
    ax.xaxis.pane.fill = False
    ax.yaxis.pane.fill = False
    ax.zaxis.pane.fill = False
    ax.grid(color='#334155', linestyle=':', linewidth=0.5)

    leg = ax.legend(loc='upper left', facecolor='#1e293b', edgecolor='#475569', fontsize=8.5)
    for text in leg.get_texts():
        text.set_color('white')

    plt.tight_layout()
    plt.savefig('fig1_v256_3d_inversion_3hcp.png', dpi=300)
    plt.close()
    print('Saved: fig1_v256_3d_inversion_3hcp.png')

# ==============================================================================
# ГРАФИК 2: S-ДУАЛЬНОСТЬ V256 И ЗАКРЫТИЕ КРОССОВЕР-РАЗРЫВА
# ==============================================================================
def plot_v256_duality_curve():
    K = np.linspace(1.2, 18.0, 1000)
    K_dual = (QUANTUM_V256 ** 2) / K
    K_envelope = np.maximum(K, K_dual)
    su2_entropy_threshold = (4.0 / 3.0) * LN_12  # ~3.3132

    fig, ax = plt.subplots(figsize=(9, 5.5), dpi=300)
    ax.plot(K, K, '--', color='#ef4444', lw=1.6, label='Direct Wilson Stiffness $K = 1/g^2$')
    ax.plot(K, K_dual, '--', color='#10b981', lw=1.6,
            label=r'Dual Branch $\mathcal{I}_{V256}(K) = \Delta_{V256}^2 / K$')
    ax.plot(K, K_envelope, color='#2563eb', lw=2.8,
            label=r'Unified Envelope $\max(K, \mathcal{I}_{V256}(K)) \geq 6.291456$')

    ax.axhline(QUANTUM_V256, color='#0284c7', ls=':', lw=1.5,
               label=r'V256 Fixed Point $K_* = \Delta_{V256} = 6.291456$')
    ax.axhline(su2_entropy_threshold, color='#dc2626', ls='-.', lw=1.5,
               label=r'SU(2) 3HCP Entropy Barrier $\frac{4}{3}\ln 12 \approx 3.313$')

    ax.scatter([QUANTUM_V256], [QUANTUM_V256], color='#0284c7', s=90, zorder=6)
    ax.fill_between(K, su2_entropy_threshold, K_envelope, color='#bfdbfe', alpha=0.35,
                    label='Guaranteed Mass Gap Regime ($\\Delta_{KP} > 0$)')

    ax.set_title('V256 Boundary-Cycle S-Duality & Elimination of the UV–IR Crossover Gap\n'
                 'Theorem: v256_duality_closes_crossover_gap (Lean 4 Verified)',
                 fontsize=11.5, fontweight='bold')
    ax.set_xlabel('Bare / Running Stiffness $K$', fontsize=10.5)
    ax.set_ylabel('Effective Dual Stiffness', fontsize=10.5)
    ax.set_ylim(0, 18)
    ax.set_xlim(1.2, 18)
    ax.grid(True, linestyle='--', alpha=0.45)
    ax.legend(loc='upper right', fontsize=8.5)

    plt.tight_layout()
    plt.savefig('fig2_v256_duality_crossover.png', dpi=300)
    plt.close()
    print('Saved: fig2_v256_duality_crossover.png')

# ==============================================================================
# ГРАФИК 3: СПЕКТРАЛЬНАЯ ЩЕЛЬ МАСС Δ_KP ДЛЯ ПРОСТЫХ КАЛИБРОВОЧНЫХ ГРУПП ЛИ
# ==============================================================================
def plot_gauge_groups_mass_gap():
    groups = ['SU(2)\n($C_2 = 3/4$)', 'SU(3) QCD\n($C_2 = 4/3$)',
              'SU(4)\n($C_2 = 15/8$)', 'SU(5)\n($C_2 = 12/5$)']
    c2_vals = [3/4, 4/3, 15/8, 12/5]
    sigma_eff = [c * QUANTUM_V256 for c in c2_vals]
    delta_kp = [s - LN_12 for s in sigma_eff]

    x = np.arange(len(groups))
    width = 0.36

    fig, ax = plt.subplots(figsize=(8.5, 5.2), dpi=300)
    rects1 = ax.bar(x - width/2, sigma_eff, width, color='#3b82f6',
                    label=r'Effective String Tension $\sigma_{\mathrm{eff}} = C_{2,\min} \cdot 6.291456$')
    rects2 = ax.bar(x + width/2, delta_kp, width, color='#10b981',
                    label=r'Kotecký–Preiss Mass Gap $\Delta_{\mathrm{KP}} = \sigma_{\mathrm{eff}} - \ln 12 > 0$')

    ax.axhline(LN_12, color='#ef4444', ls='--', lw=1.8,
               label=r'3HCP Branching Entropy $\ln 12 \approx 2.4849$')

    for rect in rects1:
        h = rect.get_height()
        ax.annotate(f'{h:.2f}', xy=(rect.get_x() + rect.get_width()/2, h),
                    xytext=(0, 3), textcoords='offset points', ha='center', fontsize=8.5)
    for rect in rects2:
        h = rect.get_height()
        ax.annotate(f'{h:.2f}', xy=(rect.get_x() + rect.get_width()/2, h),
                    xytext=(0, 3), textcoords='offset points', ha='center', fontsize=8.5,
                    fontweight='bold', color='#065f46')

    ax.set_title('Universal Yang–Mills Mass Gap Across Compact Simple Gauge Groups on 3HCP\n'
                 '($E_8$ with $C_{2,\\min}=30$ yields $\\sigma_{\\mathrm{eff}} = 188.74,\\ \\Delta_{\\mathrm{KP}} = 186.26$)',
                 fontsize=11, fontweight='bold')
    ax.set_ylabel('Dimensionless Lattice Scale Units', fontsize=10)
    ax.set_xticks(x)
    ax.set_xticklabels(groups, fontsize=9.5)
    ax.set_ylim(0, 17.5)
    ax.grid(axis='y', linestyle='--', alpha=0.45)
    ax.legend(loc='upper left', fontsize=8.5)

    plt.tight_layout()
    plt.savefig('fig3_mass_gap_spectrum_groups.png', dpi=300)
    plt.close()
    print('Saved: fig3_mass_gap_spectrum_groups.png')

if __name__ == '__main__':
    plot_3d_v256_3hcp()
    plot_v256_duality_curve()
    plot_gauge_groups_mass_gap()
