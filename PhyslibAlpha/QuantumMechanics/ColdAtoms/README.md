# 冷却原子の Lean ライブラリ

この fork では、冷却した希薄原子気体について、模型の仮定から観測量や保存則がどう導かれるかを Lean で形式化した。各ファイルの冒頭に単位、適用する模型、原典を記した。Lean と mathlib のバージョンは上流と同じ 4.36.0。

## 証明した結果

| 分野 | 模型の仮定と結果 | ソース |
|---|---|---|
| ドップラー冷却 | 低飽和の対向二光束では赤方離調で力が運動に逆らう。低速摩擦の最大点は $\delta=-\Gamma/(2\sqrt{3})$。採用した一次元の摩擦・拡散平衡では温度の最小点は $\delta=-\Gamma/2$、最小値は $\hbar\Gamma/(2k_{\mathrm B})$。 | [DopplerCooling.lean](DopplerCooling.lean) |
| サブドップラー冷却 | 一次元の lin⊥lin Sisyphus 冷却で、二準位の光ポンピング方程式を解き、周期平均の力と摩擦係数を導出。力の揺らぎによる拡散を用いる半古典近似で、平衡温度がドップラー限界を下回る条件を証明。 | [SubDoppler.lean](SubDoppler.lean) |
| σ⁺–σ⁻ 偏光勾配冷却 | $J_g=1\to J_e=2$ の弱励起モデルで定常光 Bloch 方程式を解き、赤方離調での制動と速度ゼロでの摩擦係数を導出。 | [SigmaPolarizationCooling.lean](SigmaPolarizationCooling.lean) |
| σ⁺–σ⁻ 冷却の平衡温度 | 上の摩擦係数と運動量拡散 $D=\hbar^2k^2c_D\Gamma s_0$（$c_D$ は仮定）から $k_{\mathrm B}T=D/lpha$ を導出。温度は飽和パラメータに比例して強度ゼロで消え、$\hbar\Omega^2/|\delta|$ の定数倍で上下から挟まれる。ドップラー限界を下回る条件と、反跳エネルギー $2E_{\mathrm R}\le D/lpha$ を与える模型によらない整合条件も証明。 | [SigmaPolarizationTemperature.lean](SigmaPolarizationTemperature.lean) |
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
| Bogoliubov 励起 | 一様凝縮体の線形化した 2 × 2 行列の実スペクトルを決定。反発相互作用では低運動量で位相速度が音速に近づき、その音速が位相速度の下限になる。高エネルギーでの自由粒子極限と引力側で実根を失う領域も証明。 | [Bogoliubov.lean](Bogoliubov.lean) |
| スピン交換 | スピン1、単一空間モードの非線形振幅方程式から、3成分の占有数の変化率 (J, −2J, J) を導出。総占有数と縦磁化は任意の2時刻で一致する。 | [SpinorDynamics.lean](SpinorDynamics.lean) |
| 双極子スピノル凝縮体 | 双極子テンソルの固有値、有限格子での粒子数保存、三次元連続系の局所連続の式を証明。球面平均がゼロになることから、局所 Hölder 条件と遠方の可積分性を満たす密度で双極子核のカットオフを除去。 | [DipolarTensor.lean](DipolarTensor.lean) · [DipolarSpinor.lean](DipolarSpinor.lean) · [DipolarContinuity.lean](DipolarContinuity.lean) · [DipolarPrincipalValue.lean](DipolarPrincipalValue.lean) |
| スピン1凝縮体の相互作用エネルギーの符号 | 任意の正の粒子数で、密度・スピン密度・相互作用の積分が絶対収束する全波動関数について、非負性の必要十分条件は $c_0\ge0$ かつ $c_0+c_1+\min(-c_d,2c_d)\ge0$。条件の外では粒子数を保つ Schwartz 波動関数列で負の極限を実現する。さらに、$2E_{\rm int}\ge a\int\rho^2$ が全状態で成り立つ最大の $a$ を決定。 | [DipolarStabilityCone.lean](DipolarStabilityCone.lean) |
| 双極子トルクと軌道加熱 | 一般の微分可能な一様磁場で、磁場と内部トルクの内積が非ゼーマンエネルギーの変化率に一致する。円回転場では任意の速度で、有向角力積が上に非有界であることと運動エネルギーが上に非有界であることが同値。有向角力積が時間に対して劣線形であることとゼロ加熱率も同値。臨界速度での正味加熱率は、軸トルクの時間平均が収束すればその $\Omega/2$ 倍。 | [DipolarSpinTorque.lean](DipolarSpinTorque.lean) |
| 重心振動と内部加熱 | 空間的に一様な任意の Zeeman 駆動で、安定な混合スピノルの重心は各束縛軸でトラップ固有振動数の調和振動を続ける。粒子数が正なら、重心運動の正味加熱率はゼロ。臨界円回転で運動エネルギーが非有界になることは、どの中心を選んでも横方向の密度分散が非有界になることと同値。密度が初期形状の平行移動と回転だけで運動する全軌道で非有界性を排除した。 | [DipolarCenterOfMass.lean](DipolarCenterOfMass.lean) |
| 臨界回転で保存量が許す運動エネルギー | 任意の正の粒子数で、重心・全運動量がゼロ、臨界 Jacobi エネルギーが同じ Schwartz 状態の集合上で、通常の運動エネルギーが上に非有界となる。軌道に沿った非有界性は未証明。 | [DipolarMagneticTranslation.lean](DipolarMagneticTranslation.lean) |
| 回転磁場と双極子相互作用 | 円錐を描く単位双極子のテンソルを一周期にわたって積分し、平均係数 $(3b^2-1)/2$ と、固定したスピン射影に対する積分誤差の $1/\lvert\omega\rvert$ 評価を証明。回転系の有効磁場に沿って準備したスピンについては、Zeeman 方程式と魔法角での消失を同時に満たす。 | [DipolarRotatingField.lean](DipolarRotatingField.lean) |
| 三次元スピン1 GP 解の高速回転極限 | 自由空間で、双極子相互作用の両端のスピン軸を同じ速さで回す。任意のフーリエ $L^1$ 初期値に対し、全周波数に共通の局所時間区間で解は一意で、回転系の波動関数は永年平均方程式の解に一様収束する。残る双極子項は $cD_{zz}(J_z\otimes J_z-(J_x\otimes J_x+J_y\otimes J_y)/2)$。逆フーリエ変換後も全位置・全成分で一様収束する。 | [DipolarFastRotation.lean](DipolarFastRotation.lean) · [DipolarRotatingGP.lean](DipolarRotatingGP.lean) |
| 磁化した背景からの相対周期枝 | 軸対称トラップで平均磁場と背景の全スピンが軸まわりに非零のトルクを与えると、その空間波形に位相を除いて近づく相対周期解は存在しない。時刻一様の粒子ノルム距離には駆動振幅に依存しない正の下限がある。一般のトラップでも、微分可能な枝では磁化の一次応答と磁場の時間微分の内積を一周期積分するとゼロになる。 軸対称の場合、背景の横磁化に時間変化があれば、平均ゼロの連続周期磁場のうち、トルク条件を満たすものは余次元 1 の閉部分空間をなす。このような背景を可算個指定しても、すべての背景への接近を同時に排除する磁場は稠密。 | [DipolarReturnTorque.lean](DipolarReturnTorque.lean) · [DipolarTorqueWaveforms.lean](DipolarTorqueWaveforms.lean) |
| 非一様な定常凝縮体の相対周期枝 | 任意の定常スカラー GP 軌道をもつ極性スピン1凝縮体で、連続な任意の周期磁場波形に対し、駆動振幅ゼロを通る実解析的な初期スピン軸と一周期内のスピン振幅を構成した。三次元強解は全時刻で同じ空間密度を保ち、一周期位相は $e^{-i\mu P}$。任意の波形について、磁場の時間順序積分から得る最初の非零の反対称係数に平行な単位軸が、枝の存在する初期軸のすべて。全係数がゼロなら全軸で枝が存在する。一次は一周期の磁場積分の2倍。平均ゼロなら二次は $\int_0^P B(t)\times(\int_0^t B(s)\,ds)\,dt$ で、これも消える場合には高次の判定が適用できる。中点反転で符号が変わる波形では任意に指定した初期軸から全駆動振幅で続く。 | [相対周期解](DipolarPolarFloquet.lean)・[解析的な枝](DipolarPolarBranch.lean) |
| 非相互作用トラップのスピンと本質スペクトル | 正の三次元調和トラップ、連続磁場、空間について Schwartz 級の各背景成分を仮定する。任意の Hermite 準位の位相で補正した有界な一周期発展が存在するとき、倍化作用素の全スペクトルと Fredholm 本質スペクトルはともに $\{z\eta\}$ に一致する。$z$ はスピンの一周期作用素の固有値、$\eta$ はトラップ位相が生成する閉部分群を動く。コンパクト摂動後もこの集合は本質スペクトルに含まれる。 | [全スペクトル](DipolarFreeFullSpectrum.lean)・[Hermite 基底の完全性](DipolarHermiteCompleteness.lean)・[コンパクト摂動](DipolarFreeSpinSpectrum.lean) |
| 円回転磁場での Floquet 乗数の調整 | 磁場 $(p\cos\Omega t,p\sin\Omega t,z)$ が整数周すると、スピンの一周期固有値は $1,e^{\pm iP\sqrt{p^2+(z-\Omega)^2}}$。任意の非零の定常スカラー軌道から三次元の強い線形化モードとして実現できる。単位等方トラップ、密度接触結合ゼロ、周期 $2\pi$ の具体例では、Hermite 準位と他の二つの結合を固定して、横振幅だけで任意に指定した単位円上の乗数を実現する。有界な一周期発展が存在するとき、縦方向の粒子スペクトルは全振幅で $\{1\}$。 | [DipolarCircularSpectrum.lean](DipolarCircularSpectrum.lean) |
| 極性背景のスピン回転モード | 空間一様な連続周期磁場と任意の非零の定常スカラー軌道に対し、一周期で戻る単位スピン軸が存在する。スピンの一周期回転行列のすべての固有値が、この背景まわりの三次元 BdG 方程式の強い Floquet モードとして実現する。密度接触・スピン接触・双極子結合は任意。 | [DipolarDirectorModes.lean](DipolarDirectorModes.lean) |
| 極性背景の縦方向 Floquet スペクトル | 密度接触結合がゼロで、三方向のトラップ周波数が正のとき、任意の二つの Hermite 準位の周波数差が、同じ実スピン軸に沿う強い線形化モードを与える。連続な周期磁場と一周期で戻る軸を取り、スピン接触結合・双極子結合は任意でよい。励起エネルギーをいくらでも大きくしたときの相対位相の集積集合は、三つの基本位相が生成する閉部分群に一致する。一部の量子数が低いままでもよい。強解の一周期発展が有界作用素に延長されると、この集合は倍化した作用素の Fredholm 本質スペクトルに含まれ、任意のコンパクト摂動を加えてもこの包含は保たれる。一方向でも回転数が有理なら、実現されるすべての縦方向の固有値は無限重複。スピン接触・双極子結合を変えた二つの発展は、縦方向の粒子モードの閉線形包上で一致する。この閉線形包への制限では、通常のスペクトルも Fredholm 本質スペクトルも基本位相の生成する閉部分群に等しい。 | [制限作用素のスペクトル](DipolarLongitudinalSpectrum.lean)・[対角作用素の一般定理](../../Mathematics/Analysis/DiagonalSpectrum.lean)・[本質スペクトルと重複度](DipolarHarmonicEssential.lean)・[Hermite モードと集積集合](DipolarHarmonicModes.lean)・[コンパクト群の一般定理](../../Mathematics/Analysis/CompactPhaseRecurrence.lean) |
| 極性スピノルの時間発展 | Cartesian 基底の一成分に任意の空間波形を準備すると、密度接触結合を固定したすべてのスピン接触結合・双極子結合・回転周波数に対して、同じ極性の局所解が厳密に成立する。密度接触結合がゼロなら全前進時間で自由発展する。 | [DipolarRotatingGP.lean](DipolarRotatingGP.lean) |
| 時間依存 Zeeman 場 | 空間一様で時間連続な任意の磁場から、全実時間で向きと内積を保つ回転を構成。複素化するとスピン1の Schrödinger 方程式を満たし、微分可能なスピノルについて回転系で Zeeman 項を消去できる。周期場では一周期行列のトレースから三つの Floquet 乗数を求め、Zeeman エネルギーの長時間平均吸収率がゼロになることを証明。 | [DipolarZeemanFlow.lean](DipolarZeemanFlow.lean) |
| 三次元トラップ中の高速回転 | フーリエ振幅が可積分な静的ポテンシャル中で、双極子スピン1 GP の駆動解・平均解の一意性と共通局所時間区間での一様収束を証明。空間依存する Schwartz 級ポテンシャルでは運動量畳み込みが実空間の乗算に一致する。 | [DipolarTrappedGP.lean](DipolarTrappedGP.lean) |
| 異方的調和トラップでの厳密解 | 任意の三軸の積固有モードと実の極性ディレクターから出発し、密度接触結合をゼロとすると、任意のスピン接触・双極子結合および時間依存一様磁場の下で全時刻の GP 解と点ごとのエネルギー密度保存が成立。線形系では各軌道の Floquet スペクトルに軌道位相が掛かる。 | [DipolarHarmonicTrap.lean](DipolarHarmonicTrap.lean) |
| 非線形調和トラップの高速回転極限 | 三つの正の主軸振動数と任意の三成分フーリエ $L^1$ 初期値に対して、剛体回転するスピン軸を持つレンズ座標の Duhamel 方程式の解は一意。全駆動周波数に共通する正の局所時間区間で平均方程式へ収束し、再構成した波形は全位置で一様収束する。実空間の Duhamel 公式と、粒子対密度に実験室系の移行運動量で双極子記号が作用することも証明。 | [DipolarAnisotropicLens.lean](DipolarAnisotropicLens.lean) · [DipolarHarmonicLens.lean](DipolarHarmonicLens.lean) |
| 三次元連続系の Bogoliubov–Floquet スペクトル | 非線形 GP の接触・双極子力を実方向で微分し、任意の非零な相対周期強解にゲージ乗数 $1$ が存在することを証明。強い変分方程式の一周期発展が通常の $L^2$ 上の有界作用素を定める場合、全複素スペクトルを実二次作用素の可逆性および周期境界値問題の一意可解性で特徴づける。 | [DipolarContinuumFloquet.lean](DipolarContinuumFloquet.lean) · [DipolarFloquetResolvent.lean](DipolarFloquetResolvent.lean) |
| Floquet 乗数と線形摂動の増幅 | 自己無撞着な背景と粒子数を保つ自由発展のもとで、スピン1の接触・双極子相互作用から全スペクトルの複素共役・逆数対称性を導く。任意の有界な実線形一周期写像について、物理摂動の作用素ノルムの一周期あたり漸近増幅率は、複素化のスペクトル半径に等しい。さらに、稠密な $G_\delta$ 集合に属する各初期摂動について、その軌道のノルムの $n$ 乗根の上極限は同じスペクトル半径に等しい。 | [スペクトルと増幅率](DipolarReciprocalSpectrum.lean)・[一般の作用素の軌道](../../Mathematics/OperatorGrowth.lean) |
| 運動エネルギーの加熱率 | 非線形強解の瞬時仕事率を三次元運動量積分で表し、仕事率が連続なら任意の周期数で積分すると運動エネルギー差に等しい。空間一様な Zeeman 場の直接寄与は各運動量でゼロ。粒子数が一様有界なら、任意の固定運動量しきい値より上のエネルギーが全長時間正味吸収率を担う。相対周期背景の正味吸収はゼロ。複素化した線形モードの運動エネルギーは $n$ 周期で $|z|^{2n}$ 倍になり、増幅モードの長時間平均増加率は正の無限大に発散する。 | [DipolarKineticHeating.lean](DipolarKineticHeating.lean) · [DipolarContinuumFloquet.lean](DipolarContinuumFloquet.lean) |
| 一般背景の相互作用 Hessian と一周期発展 | 接触項と双極子テンソルを含む三次形式を実方向に $L^2$ ノルムで微分し、有界な背景・平均場と自由伝播から一周期写像を Dyson 級数で構成。任意の次数で作用素ノルムの打ち切り誤差を評価し、逆向きの発展から非零の位相で乗数 $0$ を排除する。稠密な波束列の初期・一周期後・二周期後の値から、非正規作用素の全スペクトルへの所属を判定できる。 | [DipolarBogoliubovGenerator.lean](DipolarBogoliubovGenerator.lean) · [DipolarFloquetExpansion.lean](DipolarFloquetExpansion.lean) · [DipolarFloquetResolvent.lean](DipolarFloquetResolvent.lean) |
| 有限振幅の長時間加熱率 | 単一軌道の周期ごとの運動量波形の増分について、遅れ相関の極限に可和な上界があれば、正味加熱率はその総和を周期で割った値になる。各周期の運動エネルギーが同じ分布に従い平均が有限なら率はほぼ確実にゼロ。不変確率測度の下では、一周期で正味の増加量の正の部分が可積分なら、平均エネルギーが無限でも同じ結論が成立する。さらに各周期の仕事率の絶対値を時間積分した量の分布が一定で平均が有限なら、任意の実時刻での長時間極限までゼロになる。 | [DipolarKineticHeating.lean](DipolarKineticHeating.lean) · [DipolarStationaryHeating.lean](DipolarStationaryHeating.lean) |
| 縦・横成分が混在する双極子気体の加熱 | 三次元トラップで全エネルギーの仕事率と粒子数保存を導出。磁場の総変動が時間に対して劣線形なら、正則な大域解の正味運動エネルギー加熱率はゼロ。周期駆動では周期の途中も含む加熱率の上限を評価。 | [DipolarMixedHeating.lean](DipolarMixedHeating.lean) |
| 円回転 Zeeman 磁場での加熱（第04題） | 軸対称トラップと安定な結合で、実験室系 GP 方程式から $H-\Omega(L_z+M_z)$ の保存を導出。横方向トラップ周波数が $\lvert\Omega\rvert$ を上回ると、既存の任意の正則大域軌道で運動エネルギーは全時刻で一様有界となり、実時間の正味加熱率はゼロ。 | [DipolarCircularHeating.lean](DipolarCircularHeating.lean) |
| 臨界回転の局所加熱 | あらゆる正則大域軌道で、固定半径の円柱内の運動エネルギーと、全空間の方位方向に直交する任意の単位方向への運動エネルギーは全時刻で有界。横半径が $o(\sqrt t)$ の観測領域では正味加熱率はゼロ。仮に総運動エネルギー $K$ が発散する時刻列があれば、運動エネルギー密度と横トラップエネルギー密度の差の $L^1$ ノルムは $o(K)$ で、横半径が $o(\sqrt K)$ の円柱の外側が占める割合は 1 に収束する。 | [DipolarEscapeLocation.lean](DipolarEscapeLocation.lean) |
| 臨界速度での円回転（第05題） | 同じ正則大域軌道で、実験室系の運動エネルギーが上に非有界となることは、横方向の密度二次モーメントが上に非有界となること、および磁場が一周するごとに測った累積 Zeeman 仕事が上に非有界となることと同値。そのいずれかを実現する初期値の存在は未解決。 | [DipolarCircularHeating.lean](DipolarCircularHeating.lean) |
| 臨界円回転の加熱率とエネルギー配分（第05・06・08題） | 運動エネルギー $K$ が発散する任意の時刻列で、磁場の累積仕事と $K$ の比は2に近づく。任意の固定間隔で観測した運動エネルギーの正味増加率が収束すれば、実時間でも同じ値に収束する。平均仕事率が収束する場合、その半分ずつを運動エネルギーと横方向のトラップエネルギーが受け取る。 | [DipolarCriticalHeatingRate.lean](DipolarCriticalHeatingRate.lean) |
| 一般の磁場での仕事と加熱（第07題） | 任意の周期場で、固定粒子数の軌道上の最大平均仕事率を場の弧長で上下から評価。軸対称トラップでは任意の亜臨界な回転系で相対弧長を測って上界を最適化できる。有界な非周期場でも、ある亜臨界回転系で相対弧長が時間に対して劣線形成長なら運動エネルギーの長時間正味加熱率はゼロ。 | [幾何学的評価](DipolarGeometricWork.lean) · [回転対称性を使う評価](DipolarRelativeWork.lean) |
| 粒子数でパラメータ付けた相対周期解の枝 | 三次元 GP 方程式を正則な枝に沿って微分すると、一周期位相の粒子数微分 $c$ が、$k$ 周期後の枝の接ベクトルに加わる位相成分 $kc\,i\psi_0$ を決める。粒子数の微分が保存され、乗数 $1$ の実固有空間が有限次元なら、$c\ne0$ で粒子数固定・位相商の後の次元は一つ減る。物理的なスピン1の接触・双極子係数と自己無撞着な平均場では、一体自由発展が粒子数を保つと、全 $L^2$ 摂動で一周期写像がシンプレクティック形式を保つ。このとき $c=0$ なら二つ減る。 | [DipolarHamiltonianHessian.lean](DipolarHamiltonianHessian.lean) · [DipolarFloquetBranch.lean](DipolarFloquetBranch.lean) · [FixedLineQuotient.lean](../../Mathematics/Modules/FixedLineQuotient.lean) |
| 有限双極子配列の Floquet 乗数 | 赤道同期枝の空間固有モードごとに接平面の変分方程式を積分し、モノドロミーの二つの乗数を計算。有限非線形配列の正規化された大域解では、周期数で平均した正味の総スピンエネルギー吸収率はゼロ。 | [DipolarLatticeFloquet.lean](DipolarLatticeFloquet.lean) |
| 回転楕円トラップの四重極流 | 二次元 Thomas–Fermi バルクで速度ポテンシャルを $-axy$ と置き、Bernoulli 条件と流束の発散から定常三次方程式を導出。静的折り返しと、四次ポテンシャルの同じ高さの極小を区別する。 | [RotatingTrapHydrodynamics.lean](RotatingTrapHydrodynamics.lean) |
| 軸方向配列の同期スピノル | 双極子結合の行和が一定 $C$ の有限配列で、回転磁場と自己無撞着な双極子場を扱う。共鳴時、軸方向磁化が逆符号の二つの一様同期磁化が存在する条件は $\lvert p\rvert<\lvert 3C\rvert$（$C\ne0$）。両方に対して、全時刻で三成分の非線形方程式を満たす規格化スピノルを構成。 | [DipolarLockedSpin.lean](DipolarLockedSpin.lean) · [DipolarSynchronousSpinor.lean](DipolarSynchronousSpinor.lean) |
| 同期磁化の一様摂動 | 実験室系のトルクから回転系の変分方程式を導出。$0<p<3C$ の赤道上の同期解には成長率 $\sqrt{p(3C-p)}$ の指数増大モードがある。傾いた枝では一様な接平面摂動の正定値二次形式を保存し、有限振幅の一様摂動にも同じ枝に留まるための定量評価を与える。 | [DipolarUniformSpinStability.lean](DipolarUniformSpinStability.lean) |
| 空間非一様なスピン波 | 有限配列の双極子結合行列の各実固有モードについて、サイトごとのトルクを微分して赤道枝・傾斜枝の線形方程式を導出。結合重みが非負で行和が正なら、傾斜枝の全実固有モードに正定値の保存量がある。 | [DipolarLatticeSpinModes.lean](DipolarLatticeSpinModes.lean) |
| 空間非一様な磁化の非線形安定性 | 共鳴駆動の軸方向有限配列について、各サイトで規格化した任意の初期磁化から、実験室系で一意な大域解が存在する。相反的かつ非負の結合重みでは、回転系で結合ごとの平方和を保存する。初期の平方和が十分小さく、各サイトが同じ傾斜枝の側にあれば、非線形時間発展で全サイトの磁化がその枝の近傍に留まることを定量的に証明。 | [DipolarLatticeConfinement.lean](DipolarLatticeConfinement.lean) · [DipolarLatticeFlow.lean](DipolarLatticeFlow.lean) |
| 周期系の双極子 GP 方程式 | 偏極を固定したスカラー凝縮体で、全フーリエモードを含む $\ell^1(\mathbb Z^3)$ 上の局所解の存在・一意性と初期値に対する Lipschitz 連続性を証明。 | [DipolarWiener.lean](DipolarWiener.lean) |
| 全空間の双極子スピン1 GP 方程式 | 連続運動量 $\mathbb R^3$ 上の $L^1$ フーリエ振幅を初期値とし、密度接触項・スピン接触項・双極子テンソルを含む Duhamel 方程式の局所解の存在、共通時間区間での一意性、初期値への Lipschitz 連続依存性を証明。双極子項の運動量移行に対するカットオフを外すと、解は共通の局所時間区間上で $L^1$ ノルムに関して一様に収束する。 | [DipolarEuclidean.lean](DipolarEuclidean.lean) |
| BCS–BEC クロスオーバー | 一様・零温度・スピン平衡の三次元接触平均場で、Nambu スペクトルとコヒーレンス因子を導出。両積分の絶対収束を示し、任意の正の密度と実数の規格化逆散乱長で連立方程式に正のギャップを持つ解がただ一つ存在し、結合に対して連続に変化することを証明。 | [BCSBEC.lean](BCSBEC.lean) · [BCSBECEquation.lean](BCSBECEquation.lean) |
| 三体 Efimov 効果 | 三つの同質量ボース粒子の Jacobi 座標から他の二チャネルの超角を求め、三チャネルの Faddeev 波から共鳴接触条件を導出。超角指数の存在・一意性、逆二乗の超動径方程式の零エネルギー解、一つの束縛モードから比 $e^{-2\pi/s}$ の準位列が生成されることを証明。 | [Efimov.lean](Efimov.lean) · [EfimovContact.lean](EfimovContact.lean) · [EfimovRadial.lean](EfimovRadial.lean) |
| 有限レンジ三体問題 | 重心を除いた三体二次形式の負の試行部分空間と Birman–Schwinger 作用素の変分判定の同値を証明した。各対が安定なら、負エネルギーの弱束縛状態を対間の Faddeev 方程式に移し、対角ブロックを除いた変分判定を得る。二体では閾値核が二乗可積分で、一次補正後の核の $L^2$ 誤差は $O(\kappa^2)$。零エネルギー Newton ポテンシャルが三次元全空間で二乗可積分となることと、源の積分がゼロであることの同値を示した。同じ係数が閾値での行列要素の右微分を決める。 | [三体二次形式](EfimovThreeBody.lean) · [二体閾値展開](EfimovPairKernel.lean) |
| Efimov の短距離壁 | 超動径 R₀ に置いたスケール不変な Robin 型の壁から短距離位相を導出。壁の条件は既存の位相条件 sin(phase)=0 と同値で、三体パラメータは $\kappa_0=e^{(artheta-\gamma)/s}/R_0$。壁を $e^{\pi/s}$ 倍に動かすと準位列が一段ずれる。 | [EfimovWall.lean](EfimovWall.lean) |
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
- GP の階層一意性は有界衝突作用素を仮定する。三次元 GP スケーリング $N^2 V(Nx)$ に対し、時間発展する多体状態から相関を導き、特異な極限階層を同定する定理は未形式化。有限モードでは Hartree 積状態が有界階層の一意な解であることを `HartreeUniqueness` で示した。連続空間の Hartree 階層には未接続。
- 非線形調和トラップの収束は、剛体回転するスピン軸、三軸の正振動数、最初の焦点より前の局所レンズ座標で証明した。一般のエネルギー空間の実験室系 GP 方程式との解の同値性や焦点を越える接続は未証明。
- 三次元の Floquet スペクトルを物理的な乗数として読むには周期駆動と相対周期背景が必要になる。級数による構成は自由伝播を入力とし、背景と、そこから生じる平均場に空間 $L^\infty$ での時間連続性を要求する。強い GP 変分方程式との同定には稠密な初期記録と自由座標への変換の整合性が要る。一般の調和トラップでこの定義域と正則性を導く問題、具体的な背景のスペクトルの位置を評価する問題は残る。
- 任意の初期値に大域発展と長時間加熱率を要求すると、引力系に有限時間の反例がある。三次元の等方調和トラップ、密度結合 −1 で、滑らかでコンパクトな台をもつ実の初期波形を選ぶと、負の初期エネルギーとビリアル不等式により、球対称な極性状態の正則発展は有限時刻までに破綻する。同じ初期波形が任意の連続な空間一様 Zeeman 磁場に通用する。[RadialVirialCollapse.lean](RadialVirialCollapse.lean)
- 空間一様な時間依存磁場と静的な異方的調和トラップでは、双極子結合がゼロなら、密度結合 $c_0$ とスピン交換結合 $c_1$ が $c_0\ge0$, $c_0+c_1\ge0$ を満たすと、正則な大域強解の実時間の正味加熱率はゼロ。位置空間と運動量空間の微分の整合性、空間的減衰、局所的な積分支配を仮定し、軌道エネルギー保存を GP 方程式から導く。二つの結合条件は局所エネルギー密度が全スピノルで非負となる必要十分条件。双極子結合 $c_d$ が非零でも、全時刻でスピン密度の Fourier 成分が横方向または縦方向なら、$c_1$ をそれぞれ $c_1-c_d$ または $c_1+2c_d$ に置き換えられる。全時刻でスピン密度がゼロなら $c_0\ge0$ だけでよい。[ContactKineticHeating.lean](ContactKineticHeating.lean)
- 縦・横成分が混在しても、$c_0\ge0$ および $c_0+c_1+\min(-c_d,2c_d)\ge0$ の下で、空間一様な磁場の総変動 $V(T)=\int_0^T\sum_b|\dot B_b(t)|\,dt$ が $o(T)$ なら正味加熱率はゼロ。静磁場と $\dot B\to0$ の駆動も含む。周期 $P$ の駆動では、粒子数を $N$ とすると、実時間での率の上極限は $NV(P)/P$ 以下。非定数の周期駆動での極限の存在と実際の値、および上の偏極条件の初期値からの伝播は未証明。有限振幅の相関公式は固定した遅れでの極限と、観測周期数によらない可和な上界を使う。不変アンサンブルの結論はほとんどすべての初期状態について成立する。一般の駆動 GP 方程式からこれらの条件や不変確率測度を導くことも未証明。
- 全空間の双極子スピン1 方程式の局所適切性と運動量カットオフ解の収束はフーリエ側 $L^1$ で証明済み。逆フーリエ変換したカットオフ解は、共通の局所時間区間と全空間で一様収束する。実空間の主値核とフーリエ乗数の分布としての同一視、エネルギー空間 $H^1$ 全体での適切性、大域解は未形式化。
- サイドバンドの結果は単一調和モードの遷移率模型について成立。
- 自由空間の量子偏光勾配冷却は、連続な軸方向を持つ $\sigma^+\text{–}\sigma^-$ 模型の Hilbert–Schmidt 核について大域的な前進解の存在と一意性を証明済み。トレース級での全発展の完全正値性、既存の Hilbert–Schmidt 解との一致、定常運動量分布、冷却限界の定量評価、三次元の光モラセスは未形式化。半古典的な $\sigma^+\text{–}\sigma^-$ 模型では、運動量拡散係数の光 Bloch 方程式からの導出が残っている。
