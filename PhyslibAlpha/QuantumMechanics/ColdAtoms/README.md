# 冷却原子の Lean ライブラリ

この fork では、冷却した希薄原子気体について、模型の仮定から観測量や保存則がどう導かれるかを Lean で形式化した。各ファイルの冒頭に単位、適用する模型、原典を記した。Lean と mathlib のバージョンは上流と同じ 4.36.0。

## 証明した結果

| 分野 | 模型の仮定と結果 | ソース |
|---|---|---|
| ドップラー冷却 | 低飽和の対向二光束では赤方離調で力が運動に逆らう。低速摩擦の最大点は $\delta=-\Gamma/(2\sqrt{3})$。採用した一次元の摩擦・拡散平衡では温度の最小点は $\delta=-\Gamma/2$、最小値は $\hbar\Gamma/(2k_{\mathrm B})$。 | [DopplerCooling.lean](DopplerCooling.lean) |
| サブドップラー冷却 | 一次元の lin⊥lin Sisyphus 冷却で、二準位の光ポンピング方程式を解き、周期平均の力と摩擦係数を導出。力の揺らぎによる拡散を用いる半古典近似で、平衡温度がドップラー限界を下回る条件を証明。 | [SubDoppler.lean](SubDoppler.lean) |
| 蒸発冷却 | しきい値を超えた高エネルギー側を選択的に除くとき、残留・放出両方の重みが正なら残留原子の平均エネルギーは厳密に下がる。固定周波数の古典的調和トラップで再熱平衡化した場合、位相空間密度の増加条件は $q^3<r^4$。q は残存エネルギー比、r は残存粒子数比。 | [Evaporation.lean](Evaporation.lean) |
| Bose・Fermi 統計 | Bose モードの幾何分布を正規化し、その平均占有数を総和で評価。Fermi モードを Physlib の二状態系に接続し、化学ポテンシャルの両側で零温度極限を証明。 | [QuantumStatistics.lean](QuantumStatistics.lean) |
| 理想 Bose 気体 | 連続状態密度が $E^{s-1}$ に比例すると仮定し、占有数積分を Γ(s) と Bose 関数で評価。飽和時の励起状態容量が有限になる必要十分条件は s > 1。粒子数保存と飽和条件から平衡の一意性と凝縮率 $1-(T/T_c)^s$ を証明。 | [BoseGas.lean](BoseGas.lean) |
| 弾性 s 波散乱 | 単一チャネルの逆散乱振幅 k cot δ₀ − ik から光学定理を導出。識別可能な二粒子では正の相対波数 k に対して σ ≤ 4π/k²。等号条件と、ゼロレンジ模型の束縛状態の極の存在条件も証明。 | [Scattering.lean](Scattering.lean) |
| 磁気 Feshbach 共鳴 | 孤立した弾性共鳴のゼロレンジ模型で、共鳴磁場 B₀ における有限波数のユニタリティ上限と、B₀ + Δ における断面積の零点を証明。 | [FeshbachResonance.lean](FeshbachResonance.lean) |
| 光格子 | V sin²(kx) の周期 π/k と極小点の曲率 2Vk² を計算。そこに曲率を合わせた Physlib の調和振動子で、隣接準位間隔が $2\sqrt{V E_{\mathrm R}}$ になる。 | [OpticalLattice.lean](OpticalLattice.lean) |
| Bose–Hubbard 模型 | ホッピングがゼロで U > 0 のとき、占有数 n ≥ 1 が基底配置になる条件は U(n−1) ≤ μ ≤ Un。真空の条件、境界での縮退、一様充填が有限格子の総エネルギーを最小にすることを証明。 | [BoseHubbard.lean](BoseHubbard.lean) |
| 有限ホッピングの Mott 相 | Gutzwiller の粒子・穴変分族について Mott 状態の安定境界とローブ頂点を導出。二重井戸では二粒子の全スペクトルと弱ホッピングでの分裂を求め、平均充填1のセクターが他の全粒子数セクターより安定になる化学ポテンシャル区間を証明。 | [BoseHubbardMeanField.lean](BoseHubbardMeanField.lean) · [BoseHubbardDimer.lean](BoseHubbardDimer.lean) |
| Gross–Pitaevskii 方程式 | 一次元の解で、実外場と接触相互作用のもと局所連続の式を導出。有限区間の両端の流束が等しく、必要な微分・積分の正則性があれば、区間の粒子数は時間によらず一定。 | [GrossPitaevskii.lean](GrossPitaevskii.lean) |
| Gross–Pitaevskii スケーリング | 三次元のゼロエネルギー動径散乱方程式を積分し、相関で重み付けした相互作用核の積分が $8\pi a$ になることを証明。その核を縮めると、畳み込みが密度との局所積に収束し、結合定数 $8\pi a$ の三次非線形項を得る。 | [GrossPitaevskiiScaling.lean](GrossPitaevskiiScaling.lean) |
| Bogoliubov 励起 | 一様凝縮体の線形化した 2 × 2 行列の実スペクトルを決定。反発相互作用では低運動量で位相速度が音速に近づき、その音速が位相速度の下限になる。高エネルギーでの自由粒子極限と引力側で実根を失う領域も証明。 | [Bogoliubov.lean](Bogoliubov.lean) |
| スピン交換 | スピン1、単一空間モードの非線形振幅方程式から、3成分の占有数の変化率 (J, −2J, J) を導出。総占有数と縦磁化は任意の2時刻で一致する。 | [SpinorDynamics.lean](SpinorDynamics.lean) |
| 双極子スピノル凝縮体 | 双極子テンソルの縦・横固有値、フーリエモードの Maxwell 条件、対称な非局所相互作用のエネルギー変分を証明。有限格子での粒子数保存と、カットオフ付き三次元連続系での局所連続の式を導出。 | [DipolarTensor.lean](DipolarTensor.lean) · [DipolarSpinor.lean](DipolarSpinor.lean) · [DipolarContinuity.lean](DipolarContinuity.lean) |
| BCS–BEC クロスオーバー | 一様・零温度の接触平均場で、Nambu 行列のスペクトルと規格化されたコヒーレンス因子を導出。励起極小が化学ポテンシャルの符号で変わること、ギャップ固定時の化学ポテンシャルの一意性と、くりこまれたギャップ方程式の符号条件を証明。両方の方程式を化学ポテンシャルとギャップの比で無次元化。 | [BCSBEC.lean](BCSBEC.lean) |
| 三体 Efimov 効果 | 三つの同種ボース粒子のゼロレンジ模型で、正の超角指数の存在と一意性を証明。超動径の短距離位相条件を解き、隣接準位の束縛エネルギー比が $e^{-2\pi/s}$ で、準位列が解離閾値に集積することを示す。 | [Efimov.lean](Efimov.lean) |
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
```

公理検査は各モジュールに属する宣言を列挙し、推移的な依存を調べる。許容するのは Lean・mathlib の標準公理 `propext`、`Classical.choice`、`Quot.sound`。

## 形式化の境界

- 有限ホッピングの相境界は一サイトの Gutzwiller 平均場変分族に対するもの。熱力学極限の厳密な臨界点は未形式化。
- BCS–BEC の二つの自己無撞着方程式を同時に解き、全結合範囲にわたる解をつなぐ定理は未形式化。
- Efimov 準位は普遍的な超角方程式と超動径の位相条件から導出。微視的な三体 Hamiltonian のスペクトルから位相条件を得る段階は未形式化。
- Gross–Pitaevskii スケーリングでは二体相関を入れた衝突項の局所極限を証明。時間発展する多体密度行列から二体相関を導き、GP 階層の一意性で力学極限を同定する段階は未形式化。
- 双極子連続系の証明はカットオフ付きの方程式について成立。特異核のカットオフ除去と連続系の解の存在・一意性は未形式化。
- サブドップラー冷却の証明は lin⊥lin、弱励起・半古典模型について成立。ほかの偏光配置、多準位系、量子反跳を含む低速域は未形式化。
