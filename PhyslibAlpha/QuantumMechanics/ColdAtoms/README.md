# 冷却原子の Lean ライブラリ

この fork では、冷却した希薄原子気体について、模型の仮定から観測量や保存則がどう導かれるかを Lean で形式化した。各ファイルの冒頭に単位、適用する模型、原典を記した。Lean と mathlib のバージョンは上流と同じ 4.36.0。

## 証明した結果

| 分野 | 模型の仮定と結果 | ソース |
|---|---|---|
| ドップラー冷却 | 低飽和の対向二光束では赤方離調で力が運動に逆らう。低速摩擦の最大点は $\delta=-\Gamma/(2\sqrt{3})$。採用した一次元の摩擦・拡散平衡では温度の最小点は $\delta=-\Gamma/2$、最小値は $\hbar\Gamma/(2k_{\mathrm B})$。 | [DopplerCooling.lean](DopplerCooling.lean) |
| サブドップラー冷却 | 一次元の lin⊥lin Sisyphus 冷却で、二準位の光ポンピング方程式を解き、周期平均の力と摩擦係数を導出。力の揺らぎによる拡散を用いる半古典近似で、平衡温度がドップラー限界を下回る条件を証明。 | [SubDoppler.lean](SubDoppler.lean) |
| σ⁺–σ⁻ 偏光勾配冷却 | $J_g=1\to J_e=2$ の弱励起モデルで定常光 Bloch 方程式を解き、赤方離調での制動と速度ゼロでの摩擦係数を導出。 | [SigmaPolarizationCooling.lean](SigmaPolarizationCooling.lean) |
| σ⁺–σ⁻ 冷却の平衡温度 | 上の摩擦係数と運動量拡散 $D=\hbar^2k^2c_D\Gamma s_0$（$c_D$ は仮定）から $k_{\mathrm B}T=D/\alpha$ を導出。温度は飽和パラメータに比例して強度ゼロで消え、$\hbar\Omega^2/|\delta|$ の定数倍で上下から挟まれる。ドップラー限界を下回る条件と、反跳エネルギー $2E_{\mathrm R}\le D/\alpha$ を与える模型によらない整合条件も証明。 | [SigmaPolarizationTemperature.lean](SigmaPolarizationTemperature.lean) |
| 量子サイドバンド冷却 | 一次 Lamb–Dicke 近似の振動準位間の遷移率から、定常分布の存在・一意性と平均フォノン数を証明。ローレンツ型の赤・青サイドバンドで有限線幅を含む最適離調を求め、対称な反跳拡散を加えたときの平均占有数の増分を計算。 | [SidebandCooling.lean](SidebandCooling.lean) |
| 自由空間の量子偏光勾配冷却 | 軸方向が連続な $J_g=1/2 \to J_e=3/2$ の $\sigma^+\text{–}\sigma^-$ 模型。運動エネルギー、二つの対向ビームによる多準位結合、連続角度で平均した自発放出反跳を含む密度核のマスター方程式を定義し、Hilbert–Schmidt 核上に強連続な複素線形半群を構成。任意の位置・補助添字をもつ正定値核について自発放出ゲインの正値性と、放出枝・無放出枝を合わせた更新の局所的な粒子数保存を証明。運動量表示のトレース級では全発展が強連続・完全正値・トレース保存な半群をなし、任意の初期密度作用素が全時刻で密度作用素に留まることを証明した。トレース級から位置核への連続線形単射を構成し、自由運動、左右独立な運動量シフト、内部行列および連続反跳を含む自発放出ゲインが両表示で一致することを証明した。任意のトレース級初期値と全ての非負時刻で両表示の全発展が一致する。密度作用素から出発した位置核には、各時刻に正かつトレース1の代表が一意に存在する。 | [核表示](QuantumPolarizationCooling.lean)・[トレース級](QuantumRecoilChannel.lean)・[表示の対応](QuantumKernelRepresentation.lean)・[全発展の一致](QuantumOpticalKernel.lean) |
| 蒸発冷却 | しきい値を超えた高エネルギー側を選択的に除くとき、残留・放出両方の重みが正なら残留原子の平均エネルギーは厳密に下がる。固定周波数の古典的調和トラップで再熱平衡化した場合、位相空間密度の増加条件は $q^3<r^4$。q は残存エネルギー比、r は残存粒子数比。 | [Evaporation.lean](Evaporation.lean) |
| Bose・Fermi 統計 | Bose モードの幾何分布を正規化し、その平均占有数を総和で評価。Fermi モードを Physlib の二状態系に接続し、化学ポテンシャルの両側で零温度極限を証明。 | [QuantumStatistics.lean](QuantumStatistics.lean) |
| 理想 Bose 気体 | 連続状態密度が $E^{s-1}$ に比例すると仮定し、占有数積分を Γ(s) と Bose 関数で評価。飽和時の励起状態容量が有限になる必要十分条件は s > 1。粒子数保存と飽和条件から平衡の一意性と凝縮率 $1-(T/T_c)^s$ を証明。 | [BoseGas.lean](BoseGas.lean) |
| 弾性 s 波散乱 | 単一チャネルの逆散乱振幅 k cot δ₀ − ik から光学定理を導出。識別可能な二粒子では正の相対波数 k に対して σ ≤ 4π/k²。等号条件と、ゼロレンジ模型の束縛状態の極の存在条件も証明。 | [Scattering.lean](Scattering.lean) |
| 磁気 Feshbach 共鳴 | 孤立した弾性共鳴のゼロレンジ模型で、共鳴磁場 B₀ における有限波数のユニタリティ上限と、B₀ + Δ における断面積の零点を証明。 | [FeshbachResonance.lean](FeshbachResonance.lean) |
| 光格子 | V sin²(kx) の周期 π/k と極小点の曲率 2Vk² を計算。そこに曲率を合わせた Physlib の調和振動子で、隣接準位間隔が $2\sqrt{V E_{\mathrm R}}$ になる。 | [OpticalLattice.lean](OpticalLattice.lean) |
| Bose–Hubbard 模型 | ホッピングがゼロで U > 0 のとき、占有数 n ≥ 1 が基底配置になる条件は U(n−1) ≤ μ ≤ Un。真空の条件、境界での縮退、一様充填が有限格子の総エネルギーを最小にすることを証明。 | [BoseHubbard.lean](BoseHubbard.lean) |
| 有限ホッピングの Mott 相 | Gutzwiller の粒子・穴変分族について Mott 状態の安定境界とローブ頂点を導出。二重井戸では二粒子の全スペクトルと弱ホッピングでの分裂を求め、平均充填1のセクターが他の全粒子数セクターより安定になる化学ポテンシャル区間を証明。 | [BoseHubbardMeanField.lean](BoseHubbardMeanField.lean) · [BoseHubbardDimer.lean](BoseHubbardDimer.lean) |
| Bose–Hubbard 周期鎖 | 粒子数や占有数に上限を置かず、真空境界 $\mu=-2t$ を証明。斥力 $U>0$ のとき、境界以下で全体積の基底エネルギー密度がゼロ、境界より上でその熱力学的上極限が負になる。十分に低エネルギーの状態の粒子密度にも体積一様な正の下限がある。 | [BoseHubbardThermodynamic.lean](BoseHubbardThermodynamic.lean) |
| Bose–Hubbard の体積一様な評価 | 次数 z の正則グラフ上で、各サイトの占有数を N 以下に切った第二量子化 Hamiltonian を扱う。Gutzwiller 積状態の期待値は一サイト平均場汎関数のサイト数倍に厳密に一致し、基底エネルギーの上界を格子の大きさによらず与える。基底エネルギー密度を $[e_n-ztn,\ e_n]$ に挟み、平均場ローブの外では原子的 Mott 状態が基底でないことを、格子によらない δ で示す。 | [BoseHubbardBounds.lean](BoseHubbardBounds.lean) |
| Gross–Pitaevskii 方程式 | 一次元の解で、実外場と接触相互作用のもと局所連続の式を導出。有限区間の両端の流束が等しく、必要な微分・積分の正則性があれば、区間の粒子数は時間によらず一定。 | [GrossPitaevskii.lean](GrossPitaevskii.lean) |
| Gross–Pitaevskii スケーリング | 連続な反発ポテンシャルから正則な零エネルギー散乱波を構成し、散乱長の一意性と GP スケーリングでの $a/N$ 則を証明。動径方程式を積分し、相関で重み付けした相互作用核の積分が $8\pi a$ になることを証明。その核を縮めると、畳み込みが密度との局所積に収束し、結合定数 $8\pi a$ の三次非線形項を得る。 | [GrossPitaevskiiScaling.lean](GrossPitaevskiiScaling.lean) |
| BBGKY・有界階層 | 有限モードの微視的 Schrödinger 発展から BBGKY の縮約と積状態の局所三次項を導出。有界衝突作用素の階層では有限時間上の一意性を証明し、平均場型の有限粒子階層が明示された短時間区間で時間一様に収束することを示す。 | [BBGKY.lean](BBGKY.lean) · [BoundedHierarchy.lean](BoundedHierarchy.lean) · [BoundedHierarchyLimit.lean](BoundedHierarchyLimit.lean) |
| 三次元の微視的 GP 動力学 | 全粒子の自由 Laplacian と $N^2 V(Nx)$ の対相互作用による大域前進発展、ノルム保存、一体縮約の相互作用交換子、反発芯での対確率の上界を証明した。さらに、二粒子それぞれの一次微分を制御する混合 Sobolev ノルムが一様有界な状態列について、散乱核による接触項が係数 $8\pi a$ の対角トレースに収束する。残りの粒子の自由度は、粒子数ごとに異なる Hilbert 空間に取れる。対の運動量に関して可積分なら、位置空間で有限レンジの平均と同一点の波動関数の差が $L^2$ でゼロに収束する。 | [多体発展](MicroscopicHamiltonian.lean) · [微視的衝突項](MicroscopicCollision.lean) · [接触極限](MicroscopicContact.lean) |
| Hartree 積状態 | 有限モードの Hartree 方程式の解 φ について、$|\varphi\rangle\langle\varphi|^{\otimes k}$ が無限 Hartree 階層の全段を解くことを証明。積状態上で衝突項は自己無撞着ポテンシャルとの交換子になり、接触相互作用では離散 GP 方程式を与える。 | [HartreeProduct.lean](HartreeProduct.lean) |
| Hartree 階層の一意性 | 積の初期値から出発し、Hilbert–Schmidt ノルムが $k$ について高々指数的に増える階層解は Hartree 積に限ることを証明。自由伝播子をスペクトル分解で構成して相互作用描像に移し、衝突写像を $2v\sqrt{|\iota|}(k+1)$ で抑えて `unique_on` に載せる。Hartree 流の粒子数保存も示す。 | [HartreeUniqueness.lean](HartreeUniqueness.lean) |
| GP 方程式の大域適切性 | 有界で可測な二体核 $\lvert W\rvert\le C$ の GP（Hartree）方程式 $i\partial_t\psi=-\Delta\psi+(W*\lvert\psi\rvert^2)\psi$ について、$L^2$ の任意の初期値に Duhamel 形の解が全時間で一意に存在し、粒子数を保存し、初期値に $e^{3CR^2t}$ で Lipschitz 連続に依存することを証明。実空間でカットオフした双極子核を含む。土台は、等長群と球上 Lipschitz な非線形項からなる抽象的な半線形発展方程式の局所適切性、先験評価による大域延長、非線形項が引数と直交するときのノルム保存（`SemilinearEvolution`）。 | [HartreeWellPosedness.lean](HartreeWellPosedness.lean) · [SemilinearEvolution.lean](../../Mathematics/Analysis/SemilinearEvolution.lean) |
| 平均場極限（Pickl の方法） | 有限モード・有界な対相互作用 $|V|\le v$ の $N$ ボース系 $H_N=\sum_j h_j+\frac1{N-1}\sum_{i<j}V(x_i,x_j)$ と Hartree 方程式について、凝縮からの枯渇 $\alpha(t)=\|(1-|\varphi_t\rangle\langle\varphi_t|_0)\Psi_t\|^2$ が全時刻 $t\ge0$ で $\alpha(t)\le(\alpha(0)+\tfrac1{N-1})e^{10vt}$ を満たすことを証明。抽象 Hilbert 空間で Pickl の評価 $|\langle\Psi,P(m-V_j)(1-P)\Psi\rangle|\le5v(\alpha+1/M)$ を示し、一体演算子 $A\mapsto A_j$ の星準同型、平均場恒等式 $p_jV_{0j}p_j=m_0p_j$、交換対称性と規格化の保存を経て Grönwall で閉じる。 | [MeanFieldEstimate.lean](MeanFieldEstimate.lean) · [ManyBodyOperators.lean](ManyBodyOperators.lean) · [MeanFieldLimit.lean](MeanFieldLimit.lean) |
| ボース Fock 空間 | 有限モードの占有数表示で生成消滅演算子を定義し、正準交換関係 $[a_x,a_y^\dagger]=\delta_{xy}$、真空の消滅、数演算子 $a_x^\dagger a_x=n_x$ を証明。第二量子化 $d\Gamma(h)=\sum h_{xy}a_x^\dagger a_y$ について $[d\Gamma(h),a_z^\dagger]=\sum_x h_{xz}a_x^\dagger$ と全粒子数との可換性を示す。 | [FockSpace.lean](FockSpace.lean) |
| 第一量子化と第二量子化 | 配置 $x$ の占有数 $n_u=\#\{j\mid x_j=u\}$ ごとに $N$ 粒子振幅を足し $\sqrt{\prod_u n_u!/N!}$ を掛けた Fock 振幅について、$(\sum_j h_j)\Psi$ の Fock 振幅が $d\Gamma(h)$ を Fock 振幅に作用させたものに一致することを証明。粒子を一つ $u$ から $w$ へ動かす写像で (配置, 粒子) の対を数え直し、平方根の重みが計数因子を $\sqrt{n_u}\sqrt{n'_w}$ に変える。 | [FockCorrespondence.lean](FockCorrespondence.lean) |
| 有限 de Finetti（古典版） | 交換可能な $N$ 変数の確率分布について、最初の $k$ 変数の周辺分布と経験頻度による iid 混合の $\ell^1$ 距離が $k(k-1)/N$ 以下であることを証明（Diaconis–Freedman）。周辺分布は非復元抽出、iid 混合は復元抽出で、単射でない抽出の割合 $1-N(N-1)\cdots(N-k+1)/N^k\le k(k-1)/(2N)$ で抑える。ボース状態の占有数で対角な場合にあたる。 | [ClassicalDeFinetti.lean](ClassicalDeFinetti.lean) |
| コヒーレント状態による単位の分解 | 位相を $L$ 乗根の一様分布、強度を指数分布とする乱数ベクトル $z_j=\sqrt{r_j}\zeta^{\omega_j}$ について、次数 $L$ 未満のモーメント $E[z^a\bar z^b]=\delta_{ab}\prod_j a_j!$ を証明（複素 Gauss と同じ）。Fock 空間の $M$ 粒子セクターで積状態 $z^{\otimes M}$ の振幅 $c_z(n)=\sqrt{M!/\prod n_j!}\,z^n$ を定義し、$a_xc^{M+1}_z=\sqrt{M+1}\,z_xc^M_z$ と単位の分解 $E[\overline{\langle c_z,f\rangle}\langle c_z,g\rangle]=M!\langle f,g\rangle$ を示す。量子 de Finetti の測度を作る土台。 | [CoherentAverage.lean](CoherentAverage.lean) · [FockCoherent.lean](FockCoherent.lean) |
| 量子 de Finetti（Fock 空間版） | $d$ モードの $N$ ボース粒子の規格化状態について、$k$ 体密度行列 $\gamma(x,y)=\langle a_y\Psi,a_x\Psi\rangle$ と反正規順序の行列 $\alpha(x,y)=\langle a_x^\dagger\Psi,a_y^\dagger\Psi\rangle$ をそれぞれのトレース $N(N-1)\cdots(N-k+1)$、$(N+d)\cdots(N+d+k-1)$ で規格化する。$\hat\alpha$ はコヒーレント平均 $E[\rho\,|u^{\otimes k}\rangle\langle u^{\otimes k}|]$（$\rho\ge0$、$E\rho=1$、$u$ は単位ベクトル）で、積状態の確率混合になる。鍵の $\gamma\le\alpha$（$B^\dagger B\le BB^\dagger$）は Wick 展開を使わず、コヒーレント表示で $B^\dagger$ が共役シンボル $\bar\varphi$ の掛け算になることと、平均の Cauchy–Schwarz 不等式から示す。$w=\operatorname{Tr}\gamma/\operatorname{Tr}\alpha$ として $\hat\gamma-\hat\alpha=(1-w)\hat\gamma-P$（$P\succeq0$、$\operatorname{Tr}P=1-w$）なので、トレースノルムの誤差は $2(1-w)\le 2k(d+k-1)/N$。$k\le d+1$ なら $4kd/N$ 以下。 | [QuantumDeFinetti.lean](QuantumDeFinetti.lean) |
| Gibbs の変分原理 | 有限次元の Hermite 行列 $h$（$=\beta H$）について、Gibbs 状態 $e^{-h}/Z$ の対数が $-h-\log Z$ であることを示し、Klein の不等式から任意の密度行列で $\mathrm{tr}(\rho h)-S(\rho)\ge-\log Z$、Gibbs 状態で等号を証明。 | [GibbsVariational.lean](../../CondensedMatter/QuasiLocal/GibbsVariational.lean) |
| 双極子 GP 方程式の $H^s$ 適切性 | $2s>d$ の $H^s(\mathbb R^d)$（3 次元なら $H^2$）で、接触相互作用と主値の双極子核をともに有界な Fourier 乗数 $m=\hat V$ として扱い、GP 方程式が局所適切であること（存在時間はノルムの上界だけで決まり、一意で、初期値に Lipschitz 連続に依存し、ノルムが有界なら大域に延びる）と、粒子数 $\lVert u\rVert_2^2$ の保存を証明。重み $(1+\lvert\xi\rvert)^s$ を掛けた Fourier 側のプロファイルで $H^s$ を $L^2$ と同一視し、積の評価 $\lVert P(F,G)\rVert\le 2\cdot 2^s c_s\lVert F\rVert\lVert G\rVert$ を Young の不等式から導く。 | [GrossPitaevskiiSobolev.lean](GrossPitaevskiiSobolev.lean) · [SobolevProduct.lean](../../Mathematics/Fourier/SobolevProduct.lean) · [ConvolutionYoung.lean](../../Mathematics/MeasureTheory/ConvolutionYoung.lean) |
| 双極子 GP 方程式のエネルギー保存 | 偶な相互作用（接触＋双極子）について、$H^s$ 解（$s\ge t+2$、$t\ge1$、$2t>d$）がエネルギー $E=\lVert\nabla u\rVert^2+\tfrac12\int(V*\lvert u\rvert^2)\lvert u\rvert^2$ を保存することを証明。エネルギーを $H^t$ 上の微分可能な汎関数として定義し、解が $H^t$ で時間微分可能であること（優収束）、Fubini と $k(-\eta)=\overline{k(\eta)}$ によるハミルトン恒等式 $DE(\delta)=2\,\mathrm{Re}\int\overline{(4\pi^2\lvert\xi\rvert^2f+(mk)\star f)}\,\delta$ から、抽象的な保存定理 `IsMildOn.energy_eq` に載せる。 | [GrossPitaevskiiEnergy.lean](GrossPitaevskiiEnergy.lean) |
| Bogoliubov 励起 | 一様凝縮体の線形化した 2 × 2 行列の実スペクトルを決定。反発相互作用では低運動量で位相速度が音速に近づき、その音速が位相速度の下限になる。高エネルギーでの自由粒子極限と引力側で実根を失う領域も証明。 | [Bogoliubov.lean](Bogoliubov.lean) |
| スピン交換 | スピン1、単一空間モードの非線形振幅方程式から、3成分の占有数の変化率 (J, −2J, J) を導出。総占有数と縦磁化は任意の2時刻で一致する。 | [SpinorDynamics.lean](SpinorDynamics.lean) |
| 回転楕円トラップの四重極流 | 二次元 Thomas–Fermi バルクで速度ポテンシャルを $-axy$ と置き、Bernoulli 条件と流束の発散から定常三次方程式を導出。静的折り返しと、四次ポテンシャルの同じ高さの極小を区別する。 | [RotatingTrapHydrodynamics.lean](RotatingTrapHydrodynamics.lean) |
| 回転磁場中の飽和スピン | z 軸まわりに角速度 Ω で回る傾き θ の磁場。共回転系では Barnett 磁場 $\hbar\Omega/(g_F\mu_B)$ が z 方向に加わり、Larmor ベクトルは $(\omega_L\sin\theta,0,\omega_L\cos\theta-\Omega)$。長さ F のスピンのエネルギー最小はこれと逆向きで一意。軸方向成分は $x=\Omega/\omega_L$ について厳密に $-F(\cos\theta-x)/\sqrt{1-2x\cos\theta+x^2}$。1次で傾きは $x\sin\theta$、回転向きの反転による $\langle F_z
angle$ の差は $2Fx\sin^2\theta$。ギャップの最小は $\Omega=\omega_L\cos\theta$ で $\omega_L\sin\theta$。TF 回転楕円体の反磁場を含めた傾き角の停留条件。 | [RotatingFieldSpin.lean](RotatingFieldSpin.lean) |
| 回転楕円体の双極子ポテンシャル | TF 回転楕円体を構造体にまとめ、指数積分 $I_i, I_{ij}$ を形状関数 f で表す。4次多項式のポテンシャルが Poisson 方程式を満たし、z 分極の双極子ポテンシャル（O'Dell ら）を再現すること、中心の曲率 $-\partial_z^2\phi=n_0(1-f)/3$、面内異方性 $A(\kappa)=2R^2I_{xx}$、四重極因子 $Q(\kappa)=2R^2(I_{xz}-R^2I_{xxz})$、表面モードの積分 $j_l$ の漸化式と $2(j_1-j_2)=Q$。形状関数 f は構造体の入力で、符号条件 $f/D<0$（細長いと正、扁平だと負）だけを課す。そこから $I_{xz}>0$ と $A(\kappa)<1$。 | [DipolarSpheroid.lean](DipolarSpheroid.lean) |
| 傾いた分極による磁歪 | 回転楕円体の上で、分極 $(\sin\theta',0,\cos\theta')$ の双極子ポテンシャルの $x^2$ と $y^2$ の係数差 $-C_{dd}n_0A(\kappa)\sin^2\theta'/(2R^2)$ から、実効楕円率 $\tfrac34\varepsilon_{dd}A(\kappa)\sin^2\theta'\,\omega_0^2/\omega_\perp^2$。回転磁場では回転向きによる楕円率の相対差が1次で $4(\Omega/\omega_L)\cos\theta$。 | [DipolarMagnetostriction.lean](DipolarMagnetostriction.lean) |
| 磁気攪拌の線形理論 | 傾き θ で回転する分極の双極子核を、強度 $P_2(\cos\theta)$ の静的成分と Ω・2Ω で回る成分に厳密に分解。平衡（回転楕円体＋トラップ＋TF 関係＋径方向の釣り合い）を構造体にし、その上で $m=l$ 表面モード $\omega_l^2=l\omega_0^2[1-\bar\varepsilon+\tfrac32\bar\varepsilon j_l]$（$l=1$ が Kohn、$l=2$ が四重極 $\omega_Q^2=2\omega_\perp^2-\tfrac32\bar\varepsilon\omega_0^2Q(\kappa)$）、駆動楕円率、強制振動の応答と共鳴 $\Omega=\omega_Q/2$、傾きモードと駆動された傾き角。 | [MagneticStirring.lean](MagneticStirring.lean) |
| 磁気攪拌による渦の進入 | 傾き込みの定常状態の連続の式と Bernoulli 式の運動項、傾きなしで流れ $\alpha=\Omega(R_x^2-R_y^2)/(R_x^2+R_y^2)$、渦の本数 $N_v=\tfrac72L_z/(N\hbar)$、種の増幅 $\Lambda=\tfrac12\ln(N\mu a_{\rm obs}^2/E)$。TF 楕円体の形の発展 $\dot S=-(BS+SB)$、自動共鳴のスケーリングと捕獲条件 $\dot\Omega<\tfrac12(F\kappa^{1/2}/\mu_c)^{4/3}$。成長率の平方根立ち上がりから掃引の臨界周波数の 2/3 乗則。境界層の無次元化と Landau 周波数 $\Omega_L=\hbar\nu/(2m\delta R)$、非双極子での $(\Omega_L/\omega_\perp)^3=2(\nu/2)^3(a_\perp/R)^2$、平衡から決まる双極子の縁の勾配。 | [StirringNucleation.lean](StirringNucleation.lean) |
| 渦芯の Barnett しきい値 | m=−F の凝縮体自身の双極子場の横成分が m=−F+1 へ結合し、その形は $-(\sqrt3/2)\varepsilon_{dd}gn_0f\,z
| 低磁場のカーリング不安定 | 偏極した双極子凝縮体のスピンのエネルギーで、横の傾きに対する局所的な硬さは内部磁場 $\omega_L-E_d\Phi_{zz}$。反磁場の曲率 $\Phi_{zz}=(1-f)/3-\alpha\rho^2-\beta z^2$（$\alpha=-f/(2D)$、$\beta=1/R_z^2+f/D$）を回転楕円体の係数から導出。磁荷を作らないカーリングと動径のフラワーは歳差で正準共役で、$h_\varphi<0<h_r$ なら散逸なしに $\Gamma=2\pi\sqrt{-h_\varphi h_r}$ で指数成長。スピン剛性 $D'=\hbar/(4\pi m)$、調和近似のしきい値 $E_d(1-f)/3-4\sqrt{D'E_d\alpha}-\sqrt{D'E_d\beta}$ が中心の反転磁場より下にあること、しきい値はすべて「井戸の深さ − 分離型調和井戸の準位 $(2n+1)\sqrt{D'K}$」の形で、この準位が Physlib の調和振動子の固有値と一致することを証明。渦芯のしきい値（等方近似の $E_b$ と方位角チャネルの梯子、間隔 $2\sqrt{D'K_\varphi}$）も同じ形で書く。回転している凝縮体では、スピンは超流動の局所的な角速度 $v_\varphi/\rho$ だけ Larmor 周波数がずれる（渦1本で $2wD'/\rho^2$、渦格子を剛体回転に粗視化すると Ω）。回転の向きによるしきい値の差は $2B_\Omega$。傾いた回転磁場では、TF 平均の反磁場係数 $\tau_{zz}=\tfrac47(1-f)/3$ から形状異方性 $K_s=-\tfrac27E_df$ を出し、一様な磁化の遅れ $\omega_L\sin(\psi-\theta)=\Omega\sin\psi+\tfrac{K_s}2\sin2\psi$ を導出。 | [SpinCurling.lean](SpinCurling.lean) |
ho e^{-i\varphi}/(R^2-R_z^2)$（F=6）。z について奇で、巻き数 w の渦から角運動量 w−1 を生む。芯に沿った準位は振動数 $\sqrt c\,\omega_z$ の調和井戸で、z 奇の最低は第1励起準位。反転した原子が凝縮体より下に来る条件は $\hbar\omega_L<E_b=c\mu-\tfrac32\sqrt c\,\hbar\omega_z$。芯の深さ c は数値解から来るのでパラメータ。傾いた回転磁場では w=±1 のチャネル強度が $(1+\cos\theta')(2\cos\theta'-1)/2$ と $(1-\cos\theta')(1+2\cos\theta')/2$（60° で w=+1 が閉じる）、共鳴条件 $\hbar(\omega_{\rm eff}+w\Omega)=E_b$、回転向きによる共鳴磁場の差がちょうど $2B_\Omega\cos\theta$。渦がなくても雲全体が傾いて m=−5 が出ること（コヒーレント状態の傾き $\tan t=Kz\rho/(\sqrt3\omega_L)$）、芯の周りのハローの長さ $\rho_L=\sqrt{\hbar/(2m\omega_L)}$ と引力の強さ $\lambda=(1-5\varepsilon_{dd}/6)/(1-\varepsilon_{dd})$（Eu で 1.19–1.2）、中心の反磁場の曲率 $-\partial_z^2\phi=n_0(1-f)/3$ から偏極の限界 $B_c=\varepsilon_{dd}gn_0(1-f)/(6g_F\mu_B)$、非断熱な歳差の平均 $\tfrac32\theta_0^2$。 | [VortexCoreBarnett.lean](VortexCoreBarnett.lean) |
| BCS–BEC クロスオーバー | 一様・零温度・スピン平衡の三次元接触平均場で、Nambu スペクトルとコヒーレンス因子を導出。両積分の絶対収束を示し、任意の正の密度と実数の規格化逆散乱長で連立方程式に正のギャップを持つ解がただ一つ存在し、結合に対して連続に変化することを証明。 | [BCSBEC.lean](BCSBEC.lean) · [BCSBECEquation.lean](BCSBECEquation.lean) |
| 三体 Efimov 効果 | 三つの同質量ボース粒子の Jacobi 座標から他の二チャネルの超角を求め、三チャネルの Faddeev 波から共鳴接触条件を導出。超角指数の存在・一意性、逆二乗の超動径方程式の零エネルギー解、一つの束縛モードから比 $e^{-2\pi/s}$ の準位列が生成されることを証明。 | [Efimov.lean](Efimov.lean) · [EfimovContact.lean](EfimovContact.lean) · [EfimovRadial.lean](EfimovRadial.lean) |
| 有限レンジ三体問題 | 重心を除いた三体二次形式の負の試行部分空間と Birman–Schwinger 作用素の変分判定の同値を証明した。各対が安定なら、負エネルギーの弱束縛状態を対間の Faddeev 方程式に移し、対角ブロックを除いた変分判定を得る。二体では閾値核が二乗可積分で、一次補正後の核の $L^2$ 誤差は $O(\kappa^2)$。零エネルギー Newton ポテンシャルが三次元全空間で二乗可積分となることと、源の積分がゼロであることの同値を示した。同じ係数が閾値での行列要素の右微分を決める。 | [三体二次形式](EfimovThreeBody.lean) · [二体閾値展開](EfimovPairKernel.lean) |
| Efimov の短距離壁 | 超動径 R₀ に置いたスケール不変な Robin 型の壁から短距離位相を導出。壁の条件は既存の位相条件 sin(phase)=0 と同値で、三体パラメータは $\kappa_0=e^{(\vartheta-\gamma)/s}/R_0$。壁を $e^{\pi/s}$ 倍に動かすと準位列が一段ずれる。 | [EfimovWall.lean](EfimovWall.lean) |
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

- Bose–Hubbard の厳密な熱力学的境界は真空相について成立。通常の双方向最近接ホッピングで整数充填の Mott 相が消える厳密な臨界点は未形式化。臨界点の先行研究には有限サイズスケーリングによる推定がある。 [Danshita–Polkovnikov](https://arxiv.org/abs/1110.4308)
- Efimov の接触条件はゼロレンジの Faddeev 形を入力とする。有限レンジの三体 Hamiltonian では、共鳴対の結合から負固有値数の対数漸近とその係数を得る段階が残る。ゼロレンジでは、指定された位相での最初の束縛モードの存在が未形式化。壁から位相を導く段階では、Bessel 関数 $K_{is}$ の小引数漸近で定まる位相 γ を入力としている。
- GP の階層一意性は有界衝突作用素を仮定する。三次元 GP スケーリング $N^2 V(Nx)$ に対し、時間発展する多体状態から相関を導き、特異な極限階層を同定する定理は未形式化。有限モードでは Hartree 積状態が有界階層の一意な解であることを `HartreeUniqueness` で示した。連続空間の Hartree 階層には未接続。有限モード・有界相互作用の平均場極限は `MeanFieldLimit` で任意時刻・レート $1/N$ まで示した。Fock 空間と $N$ 粒子空間の対応（自由部分）、古典版の有限 de Finetti、有限次元の Gibbs 変分原理は形式化済み。非可換な量子 de Finetti 定理（$4kd/N$）は、対称部分空間上のコヒーレント状態による単位の分解 $\int|\varphi\rangle\langle\varphi|^{\otimes N}d\varphi=P_{\rm sym}/\dim$ が要るため未形式化。

- GP 方程式の適切性（issue #119, K4）は、有界核の $L^2$ 大域理論と、接触＋双極子の $H^s$（$2s>d$）局所理論・粒子数保存・エネルギー保存と、自由 Schrödinger 群の分散評価 $\lvert e^{it\Delta}f(x)\rvert\le(4\pi\lvert t\rvert)^{-n/2}\lVert f\rVert_1$（[DispersiveEstimate.lean](../../Mathematics/Fourier/DispersiveEstimate.lean)）、Riesz–Thorin 補間（[RieszThorin.lean](../../Mathematics/Analysis/RieszThorin.lean)）、1 次元 Hardy–Littlewood–Sobolev（[HardyLittlewoodSobolev.lean](../../Mathematics/MeasureTheory/HardyLittlewoodSobolev.lean)）、TT* による双対 Strichartz 評価 $\lVert\int e^{-is\Delta}F(s)\,ds\rVert_2\le C\lVert F\rVert_{L^{q'}_tL^{r'}_x}$とその双対形 $\lvert\int\langle G(t),e^{it\Delta}f\rangle dt\rvert\le C\lVert G\rVert_{L^{q'}_tL^{r'}_x}\lVert f\rVert_2$（$F,G$ は単関数の階段関数。双対評価は稠密性で $L^{q'}(\mathbb{R};L^{r'})$ 全体へ連続拡張済み、[Strichartz.lean](../../Mathematics/Fourier/Strichartz.lean)）、遅延 Duhamel 項の一様評価 $\sup_t\lVert\int_{s<t}e^{i(t-s)\Delta}F(s)\,ds\rVert_2\le C\lVert F\rVert_{L^{q'}_tL^{r'}_x}$（非斉次 Strichartz 評価の $L^\infty_tL^2_x$ 部分、[StrichartzInhomogeneous.lean](../../Mathematics/Fourier/StrichartzInhomogeneous.lean)）、斉次 Strichartz 評価 $\int\lVert e^{it\Delta}f\rVert_{L^r}^q\,dt\le(C\lVert f\rVert_2)^q$（許容対 $(q,r)$ と一般の $f\in L^2$。時間分割と正規化関数で双対性を手で実行する、[StrichartzHomogeneous.lean](../../Mathematics/Fourier/StrichartzHomogeneous.lean)）、Glassey の凸性論法の微積分部分（$V>0,\ V''\le 2c<0$ なら寿命は $(\lvert V'(0)\rvert+\sqrt{-cV(0)})/(-c)$ 以下、[GlasseyBlowup.lean](../../Mathematics/Analysis/GlasseyBlowup.lean)）、1 次元・斥力（$m\ge0$）の $H^s$（$s\ge3$）大域適切性（tame 積評価 $\lVert uv\rVert_s\le C(\lVert u\rVert_s\lVert v\rVert_1+\lVert u\rVert_1\lVert v\rVert_s)$ で非線形項を高ノルムについて線形に抑え、質量とエネルギーで $H^1$ ノルムを一様に抑え、Gronwall で $H^s$ ノルムの指数評価を出す。[GrossPitaevskiiGlobal.lean](GrossPitaevskiiGlobal.lean)）まで。非斉次 Strichartz 評価の $L^q_tL^r_x$ 部分、それを経由する $H^1$・Σ（エネルギー空間）での局所適切性、GP の解に対するビリアル恒等式は未形式化。
- 回転磁場中のスピンは長さ F の古典スピン（m=−F のコヒーレント状態の平均スピン）で扱った。磁歪は $\varepsilon_{dd}$ の1次で、形状関数 $f(\kappa)$ と z 分極のポテンシャルは入力。渦芯の深さ定数 c=0.2545 と、$l=0$ 束縛状態の存在は数値解であり未形式化。(−6,−5) 対が $F_{
- カーリング不安定では、スピンのエネルギー汎関数と2次形式の導出、内部磁場の井戸を調和振動子とみなす近似、芯の深さ c=0.2545 は入力。フラワー状態の自己無撞着解、しきい値より下の飽和した組織、回転系のスピン波スペクトルと θ=35° の安定性は数値で、未形式化。流れとの結合項の導出と、TF のモーメント $\langle\rho^2\rangle=2R^2/7$、$\langle z^2\rangle=R_z^2/7$ は入力。
- 磁気攪拌の線形理論では、指数積分の閉じた形（$I_{xxz}=(I_{xz}-I_{xx})/D$ を含む）を積分表示から導く段階と、スケーリング方程式・傾きの連続の式の導出は入力。定常分枝、等価楕円トラップの不安定窓、開始点 $\Omega_{
m on}$ と成長率の係数 G、種の増幅 Λ は未形式化。表面モードでは、多項式密度のポテンシャルの構成と $j_l$・$k_l$ の漸化式を積分表示から導く段階は入力で、変形した分枝の安定性行列は未形式化。傾き込みの定常 6 式の解、TF のモーメント $\langle x_ix_j\rangle=(S^{-1})_{ij}/7$ と渦1本の角運動量 $(1-r^2/R^2)^{5/2}$ の導出、開始点 0.7957 は未形式化。自動共鳴の臨界値 $\mu_c=0.4084$ と境界層の定数 $\nu=2.0074$ は数値で、パラメータとして扱う。反転対称性による奇パリティの選択則も未形式化。
m tot}=12$ チャネルだけを通ることも未形式化。
- サイドバンドの結果は単一調和モードの遷移率模型について成立。
- 自由空間の量子偏光勾配冷却は、連続な軸方向を持つ $\sigma^+\text{–}\sigma^-$ 模型の Hilbert–Schmidt 核について大域的な前進解の存在と一意性を証明済み。トレース級での全発展の完全正値性、既存の Hilbert–Schmidt 解との一致、定常運動量分布、冷却限界の定量評価、三次元の光モラセスは未形式化。半古典的な $\sigma^+\text{–}\sigma^-$ 模型では、運動量拡散係数の光 Bloch 方程式からの導出が残っている。
