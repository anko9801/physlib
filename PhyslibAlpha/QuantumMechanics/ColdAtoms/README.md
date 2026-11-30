# 冷却原子の Lean ライブラリ

この fork では、冷却した希薄原子気体について、模型の仮定から観測量や保存則がどう導かれるかを Lean で形式化した。各ファイルの冒頭に単位、適用する模型、原典を記した。Lean と mathlib のバージョンは上流と同じ 4.36.0。

## 証明した結果

| 分野 | 模型の仮定と結果 | ソース |
|---|---|---|
| ドップラー冷却 | 低飽和の対向二光束では赤方離調で力が運動に逆らう。低速摩擦の最大点は $\delta=-\Gamma/(2\sqrt{3})$。採用した一次元の摩擦・拡散平衡では温度の最小点は $\delta=-\Gamma/2$、最小値は $\hbar\Gamma/(2k_{\mathrm B})$。 | [DopplerCooling.lean](DopplerCooling.lean) |
| 蒸発冷却 | しきい値を超えた高エネルギー側を選択的に除くとき、残留・放出両方の重みが正なら残留原子の平均エネルギーは厳密に下がる。固定周波数の古典的調和トラップで再熱平衡化した場合、位相空間密度の増加条件は $q^3<r^4$。q は残存エネルギー比、r は残存粒子数比。 | [Evaporation.lean](Evaporation.lean) |
| Bose・Fermi 統計 | Bose モードの幾何分布を正規化し、その平均占有数を総和で評価。Fermi モードを Physlib の二状態系に接続し、化学ポテンシャルの両側で零温度極限を証明。 | [QuantumStatistics.lean](QuantumStatistics.lean) |
| 理想 Bose 気体 | 連続状態密度が $E^{s-1}$ に比例すると仮定し、占有数積分を Γ(s) と Bose 関数で評価。飽和時の励起状態容量が有限になる必要十分条件は s > 1。粒子数保存と飽和条件から平衡の一意性と凝縮率 $1-(T/T_c)^s$ を証明。 | [BoseGas.lean](BoseGas.lean) |
| 弾性 s 波散乱 | 単一チャネルの逆散乱振幅 k cot δ₀ − ik から光学定理を導出。識別可能な二粒子では正の相対波数 k に対して σ ≤ 4π/k²。等号条件と、ゼロレンジ模型の束縛状態の極の存在条件も証明。 | [Scattering.lean](Scattering.lean) |
| 磁気 Feshbach 共鳴 | 孤立した弾性共鳴のゼロレンジ模型で、共鳴磁場 B₀ における有限波数のユニタリティ上限と、B₀ + Δ における断面積の零点を証明。 | [FeshbachResonance.lean](FeshbachResonance.lean) |
| 光格子 | V sin²(kx) の周期 π/k と極小点の曲率 2Vk² を計算。そこに曲率を合わせた Physlib の調和振動子で、隣接準位間隔が $2\sqrt{V E_{\mathrm R}}$ になる。 | [OpticalLattice.lean](OpticalLattice.lean) |
| Bose–Hubbard 模型 | ホッピングがゼロで U > 0 のとき、占有数 n ≥ 1 が基底配置になる条件は U(n−1) ≤ μ ≤ Un。真空の条件、境界での縮退、一様充填が有限格子の総エネルギーを最小にすることを証明。 | [BoseHubbard.lean](BoseHubbard.lean) |
| Gross–Pitaevskii 方程式 | 一次元の解で、実外場と接触相互作用のもと局所連続の式を導出。有限区間の両端の流束が等しく、必要な微分・積分の正則性があれば、区間の粒子数は時間によらず一定。 | [GrossPitaevskii.lean](GrossPitaevskii.lean) |
| Bogoliubov 励起 | 一様凝縮体の線形化した 2 × 2 行列の実スペクトルを決定。反発相互作用では低運動量で位相速度が音速に近づき、その音速が位相速度の下限になる。高エネルギーでの自由粒子極限と引力側で実根を失う領域も証明。 | [Bogoliubov.lean](Bogoliubov.lean) |
| スピン交換 | スピン1、単一空間モードの非線形振幅方程式から、3成分の占有数の変化率 (J, −2J, J) を導出。総占有数と縦磁化は任意の2時刻で一致する。 | [SpinorDynamics.lean](SpinorDynamics.lean) |
| 飛行時間による温度測定 | 有限な二次モーメントを持つ位置・速度分布について、自由膨張時の空間分散を共分散込みで計算。等間隔の3時刻で二階差分を取ると初期相関が消え、速度分散を復元できる。温度への換算には等分配則を仮定する。 | [TimeOfFlight.lean](TimeOfFlight.lean) |

## Lean で使う

```lean
import PhyslibAlpha.QuantumMechanics.ColdAtoms.Scattering

open ColdAtoms.Scattering

example (q : ℝ) {k : ℝ} (hk : 0 < k) :
    crossSection q k ≤ 4 * Real.pi / k ^ 2 :=
  crossSection_le_unitarity q hk

#print axioms ColdAtoms.Scattering.crossSection_le_unitarity
```

## 検証の再現

elan と Git を用意し、fork のルートで実行する。

```sh
lake exe get_cache
lake build Physlib QuantumInfo PhyslibAlpha
lake env lean scripts/check_cold_atoms.lean
lake env leanchecker PhyslibAlpha.QuantumMechanics.ColdAtoms
```

公理検査は各モジュールに属する宣言を列挙し、推移的な依存を調べる。許容するのは Lean・mathlib の標準公理 `propext`、`Classical.choice`、`Quot.sound`。最後のコマンドはコンパイル済みの各モジュールの宣言を Lean のカーネルで再検査する。

## 形式化の境界

上の表がこの fork で追加した証明の範囲を示す。たとえば Bose 気体の結果は半古典的な状態密度を出発点とし、Gross–Pitaevskii の保存則は方程式を満たす解について成立する。微視的多体 Hamiltonian からの GP 極限、有限ホッピングでの Mott 転移、サブドップラー冷却、BCS–BEC クロスオーバー、三体 Efimov 効果、双極子相互作用を含む多成分凝縮体は、この一覧に含めていない。
