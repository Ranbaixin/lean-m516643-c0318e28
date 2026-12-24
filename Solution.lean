module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped RealInnerProductSpace
namespace FourPointWeber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma antipodal_aux {s d f : ℝ} (hd : 0 < d) (hf : 0 < f)
    (hs : 0 ≤ s) (hs1 : s < 1) (hsq : d^2+f^2 = 2*(1+s^2)) (hdf : 2 ≤ d+f)
    {e u v : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : d • u + f • v = -(2*s) • e) :
    (1+s^2)*‖u+v‖^2 ≤ 4*s^2 ∧ ‖u+v‖^2 ≤ -2*s*⟪e,u+v⟫ := by
  have raw : ‖d • u + f • v‖^2 = 4*s^2 := by
    rw [h, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith), he]
    ring
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hd.le,
    Real.norm_of_nonneg hf.le, hu, hv, real_inner_smul_left, real_inner_smul_right] at raw
  have ip : ⟪u,v⟫ ≤ 0 := by
    by_contra! hp
    nlinarith only [mul_pos (mul_pos hd hf) hp, hsq, raw,
      mul_pos (sub_pos.mpr hs1) (show 0 < 1+s by linarith)]
  have hnorm : ‖u+v‖^2 = 2+2*⟪u,v⟫ := by
    rw [norm_add_sq_real,hu,hv]
    ring
  constructor
  · rw [hnorm]
    linarith only [raw, hsq, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d-f)) ip,
      congrArg (fun x : ℝ => x*⟪u,v⟫) hsq]
  · have hdot : ⟪d • u + f • v, u+v⟫ = -2*s*⟪e,u+v⟫ := by
      rw [h, real_inner_smul_left]
      ring
    rw [← hdot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu,hv, real_inner_comm u v]
    linarith only [hnorm, mul_nonneg (sub_nonneg.mpr hdf) (sq_nonneg ‖u+v‖),
      congrArg (fun x : ℝ => (d+f)*x) hnorm]

private lemma antipodal {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    {e z : E} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) :
    let H := NormedSpace.normalize (z - s • e) + NormedSpace.normalize (-z - s • e)
    (1+s^2)*‖H‖^2 ≤ 4*s^2 ∧ ‖H‖^2 ≤ -2*s*⟪e,H⟫ := by
  have he' : ‖s • e‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs, he, mul_one]
  have hn {w : E} (hw : ‖w‖ = 1) : w - s • e ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, he'] at hw
    exact hs1.ne hw
  have hu := hn hz
  have hv := hn (show ‖-z‖ = 1 by rw [norm_neg,hz])
  apply antipodal_aux (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv) hs hs1 _ _ he
    (NormedSpace.norm_normalize hu) (NormedSpace.norm_normalize hv)
  · rw [NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]
    module
  · rw [norm_sub_sq_real, norm_sub_sq_real, norm_neg, hz, he', inner_neg_left]
    ring
  · have h := norm_sub_le (z - s • e) (-z - s • e)
    rw [show z - s • e - (-z - s • e) = (2 : ℝ) • z by module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hz,mul_one] at h
    exact h

private lemma coefficient {p s d : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1)
    (hd0 : 0 ≤ d) (h : d^2 = 1 - 2*s*p + s^2) :
    ∃ a : ℝ, (p-s)*(2*p-s) ≤ a ∧ a ≤ 2*p^2 ∧
      d * (a*s+2*(p-s)) = 2*(p-s) := by
  have pp := hs.trans hsp
  have hh : 0 ≤ 1-p^2 := by nlinarith
  have hl : 1-p*s ≤ d := by
    have sq : (1-p*s)^2 ≤ d^2 := by
      linarith only [h,mul_nonneg (sq_nonneg s) hh]
    nlinarith
  have hd : 0 < d := by nlinarith only [hl, hsp, hp, pp, mul_nonneg (sub_nonneg.mpr hsp) pp]
  have hm : 0 ≤ (p-s)*(2*p-s) :=
    mul_nonneg (sub_nonneg.mpr hsp) (by linarith)
  have hu : d ≤ 1 := by
    nlinarith only [h,mul_nonneg hs (show 0 ≤ 2*p-s by linarith)]
  have hde := mul_pos hd (show 0 < 1+d by linarith)
  let a := 2 * ((p-s)*(2*p-s)) / (d*(1+d))
  have ha : a * (d*(1+d)) = 2 * ((p-s)*(2*p-s)) := div_mul_cancel₀ _ hde.ne'
  refine ⟨a, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hde).mpr
    linarith only [mul_le_mul_of_nonneg_left (show d*(1+d) ≤ 2 by nlinarith) hm]
  · apply (div_le_iff₀ hde).mpr
    have hb : 2 - 3*p*s+s^2 ≤ d*(1+d) := by linarith only [hl,h]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg p),
      mul_nonneg (mul_nonneg hs hh) (show 0 ≤ 3*p-s by linarith)]
  · apply mul_right_cancel₀ (show 1+d ≠ 0 by linarith)
    linarith only [congrArg (fun x : ℝ => s*x) ha, congrArg (fun x : ℝ => (p-s)*x) h]

private lemma centered {p s : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1)
    {e x y : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x+y = (2*p) • e) :
    ∃ a : ℝ, (p-s)*(2*p-s) ≤ a ∧ a ≤ 2*p^2 ∧
      NormedSpace.normalize (x-s • e) + NormedSpace.normalize (y-s • e) =
        (a*s+2*(p-s)) • e := by
  have shift (w z : E) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (hwz : w+z = (2*p) • e) :
      ‖w-s • e‖^2 = 1 - 2*s*p + s^2 := by
    by_cases hp0 : p = 0
    · have : s = 0 := by linarith
      simp [this,hw]
    have hproj : ⟪w,e⟫ = p := by
      have hw' : ‖(2*p) • e - w‖^2 = 1 := by rw [← hwz, add_sub_cancel_left,hz,one_pow]
      have pp := hs.trans hsp
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 2*p),he,hw,
        real_inner_smul_left,real_inner_comm] at hw'
      apply mul_left_cancel₀ hp0
      linarith only [hw']
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs,hw,he,real_inner_smul_right,hproj]
    ring
  have hx' := shift x y hx hy hxy
  have hy' := shift y x hy hx ((add_comm y x).trans hxy)
  have heq : ‖x - s • e‖ = ‖y - s • e‖ := by
    nlinarith only [hx',hy', norm_nonneg (x-s • e),norm_nonneg (y-s • e)]
  obtain ⟨a,ha,hb,hc⟩ := coefficient hs hsp hp (norm_nonneg _) hx'
  refine ⟨a,ha,hb,?_⟩
  have hn : x-s • e ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, norm_smul, Real.norm_of_nonneg hs, he, mul_one] at hx
    linarith
  have hid := norm_pos_iff.mpr hn
  apply (smul_right_injective E hid.ne')
  dsimp only
  rw [smul_add, NormedSpace.norm_smul_normalize, smul_smul, hc, heq,
    NormedSpace.norm_smul_normalize]
  rw [show x - s • e + (y - s • e) = (x+y) - (2*s) • e by module,hxy]
  module

private lemma small_coefficient {p s a : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1)
    (ha : (p-s)*(2*p-s) ≤ a) (ha' : a ≤ 1) :
    4*(1-a) ≤ (4-2*p^2-a^2)*(1+s^2) := by
  let b := (p-s)*(2*p-s)
  have h1 : (1+s^2)*(2*p-s)^2 ≤ 4 := by
    have h2 : (2*p-s)^2 ≤ (2-s)^2 := by nlinarith
    calc
      _ ≤ (1+s)*(2-s)^2 := by
        apply mul_le_mul (by nlinarith) h2 (sq_nonneg _) (by linarith)
      _ ≤ 4 := by linarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 3-s by linarith)]
  have h2 : 0 ≤ 4 - (1+s^2)*(a+b) := by
    have hb : a+b ≤ 2 := by dsimp only [b]; linarith only [ha,ha']
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+s^2 by nlinarith),
      show s^2 ≤ 1 by nlinarith]
  have h3 : 4*(1-b) ≤ (4-2*p^2-b^2)*(1+s^2) := by
    dsimp only [b]
    linarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-p^2 by nlinarith),
      mul_nonneg (sq_nonneg (p-s)) (show 0 ≤ 6-(1+s^2)*(2*p-s)^2 by linarith)]
  have hba : 0 ≤ a-b := sub_nonneg.mpr ha
  linarith only [h3, mul_nonneg hba h2]

private lemma combine {p s a : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1)
    (ha : (p-s)*(2*p-s) ≤ a) (ha' : a ≤ 2*p^2)
    {e H : E} (he : ‖e‖ = 1)
    (hH : (1+s^2)*‖H‖^2 ≤ 4*s^2) (hI : ‖H‖^2 ≤ -2*s*⟪e,H⟫) :
    ‖(a*s) • e + H‖^2 + min (4*(1-p^4)) (2*p^2)*s^2 ≤ 4*s^2 := by
  have ha0 : 0 ≤ a := le_trans (mul_nonneg (sub_nonneg.mpr hsp)
    (show 0 ≤ 2*p-s by linarith)) ha
  have hV : ‖(a*s) • e + H‖^2 ≤ a^2*s^2 + (1-a)*‖H‖^2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg ha0 hs), he,
      real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hI ha0]
  rcases le_total a 1 with h | h
  · have hA := small_coefficient hs hsp hp ha h
    have hB : (1-a)*‖H‖^2 ≤ (4-2*p^2-a^2)*s^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+s^2 by nlinarith)
      linarith only [mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_right hA (sq_nonneg s)]
    linarith only [hV, hB, mul_le_mul_of_nonneg_right (min_le_right (4*(1-p^4)) (2*p^2))
      (sq_nonneg s)]
  · have hB : a^2 ≤ 4*p^4 := by nlinarith only [ha0,ha',sq_nonneg p]
    linarith only [hV, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg ‖H‖),
      mul_le_mul_of_nonneg_right hB (sq_nonneg s),
      mul_le_mul_of_nonneg_right (min_le_left (4*(1-p^4)) (2*p^2)) (sq_nonneg s)]

/-- Quantitative full-segment Weber inequality when two of the sites are antipodes.
The axial coordinate is p = ‖x+y‖/2 and the shift is s = tp. -/
theorem antipodal_gap (e x y z : E) (p s : ℝ)
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x + y = (2*p) • e) (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1) :
    let N := fun u : E => NormedSpace.normalize (u-s • e)
    ‖N x + N y + N z + N (-z) - (2*(p-s)) • e‖^2 +
      min (4*(1-p^4)) (2*p^2)*s^2 ≤ 4*s^2 := by
  dsimp only
  obtain ⟨a,ha,hb,hc⟩ := centered hs hsp hp he hx hy hxy
  obtain ⟨hH,hI⟩ := antipodal hs (lt_of_le_of_lt hsp hp) he hz
  rw [hc]
  have expand (u v : E) :
      (a*s+2*(p-s)) • e + u + v - (2*(p-s)) • e = (a*s) • e + (u+v) := by module
  rw [expand]
  exact combine hs hsp hp ha hb he hH hI


private lemma side_bounds {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    1-s ≤ ‖x-s • e‖ ∧ |1-‖x-s • e‖| ≤ s ∧
    ‖x-s • e‖^2 = 1 - 2*s*⟪x,e⟫ + s^2 := by
  have hse : ‖s • e‖ = s := by rw [norm_smul,Real.norm_of_nonneg hs,he,mul_one]
  have h := abs_norm_sub_norm_le x (x-s • e)
  rw [hx,sub_sub_cancel,hse] at h
  refine ⟨by linarith only [(abs_le.mp h).2],h,?_⟩
  rw [norm_sub_sq_real,hse,hx,real_inner_smul_right]
  ring

private lemma axial_control {e x y b : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (v : x+y+b = (2*p) • e) :
    p * (|⟪x,e⟫-p| + |⟪y,e⟫-p|) ≤ ‖b‖ := by
  have hs := congrArg (fun w : E => ⟪w,e⟫) v
  change ⟪x+y+b,e⟫ = ⟪(2*p) • e,e⟫ at hs
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at hs
  have hbe := abs_real_inner_le_norm b e
  rw [he,mul_one] at hbe
  have hbs : |⟪x,e⟫+⟪y,e⟫-2*p| ≤ ‖b‖ := by
    rw [show ⟪x,e⟫+⟪y,e⟫-2*p = -⟪b,e⟫ by linarith only [hs], abs_neg]
    exact hbe
  have hbs' := (mul_le_mul_of_nonneg_left hbs hp).trans
    (mul_le_of_le_one_left (norm_nonneg b) hp1.le)
  have hd := congrArg (fun w : E => ⟪x-y,w⟫) v
  change ⟪x-y,x+y+b⟫ = ⟪x-y,(2*p) • e⟫ at hd
  rw [inner_add_right, inner_add_right, inner_sub_left, inner_sub_left, real_inner_smul_right,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx,hy,
    real_inner_comm x y] at hd
  have hb := (abs_real_inner_le_norm (x-y) b).trans
    (mul_le_mul_of_nonneg_right (norm_sub_le x y) (norm_nonneg b))
  rw [hx,hy] at hb
  rw [inner_sub_left] at hb hd
  have l1 := mul_le_mul_of_nonneg_left (le_abs_self (⟪x,e⟫+⟪y,e⟫-2*p)) hp
  have l2 := mul_le_mul_of_nonneg_left (neg_le_abs (⟪x,e⟫+⟪y,e⟫-2*p)) hp
  rcases le_total 0 (⟪x,e⟫-p) with h | h <;> rcases le_total 0 (⟪y,e⟫-p) with j | j
  · rw [abs_of_nonneg h, abs_of_nonneg j]
    linarith only [hbs',l1]
  · rw [abs_of_nonneg h, abs_of_nonpos j]
    linarith only [hd,(abs_le.mp hb).2]
  · rw [abs_of_nonpos h, abs_of_nonneg j]
    linarith only [hd,(abs_le.mp hb).1]
  · rw [abs_of_nonpos h, abs_of_nonpos j]
    linarith only [hbs',l2]

private lemma scale_error {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1)
    {s p d : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1) (hd : 0 < d)
    (hd2 : d^2 = 1 - 2*s*p + s^2) :
    (1-p) * ‖NormedSpace.normalize (x-s • e) - d⁻¹ • (x-s • e)‖ ≤
      2*s * |⟪x,e⟫-p| := by
  obtain ⟨hl,_,hq⟩ := side_bounds he hx hs
  have hn : x-s • e ≠ 0 := norm_pos_iff.mp (by linarith)
  let W := NormedSpace.normalize (x-s • e) - d⁻¹ • (x-s • e)
  have heq : d * ‖W‖ = |d-‖x-s • e‖| := by
    rw [← Real.norm_of_nonneg hd.le,← norm_smul]
    have hW : d • W = (d-‖x-s • e‖) • NormedSpace.normalize (x-s • e) := by
      dsimp only [W]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hd.ne',one_smul,sub_smul,
        NormedSpace.norm_smul_normalize]
    rw [hW,norm_smul,Real.norm_eq_abs,NormedSpace.norm_normalize hn,mul_one,Real.norm_of_nonneg hd.le]
  have hre : (d + ‖x-s • e‖) * |d-‖x-s • e‖| = 2*s * |⟪x,e⟫-p| := by
    rw [← abs_of_nonneg (show 0 ≤ d+‖x-s • e‖ by linarith),← abs_mul,
      ← abs_of_nonneg (show 0 ≤ 2*s by linarith),← abs_mul]
    congr 1
    linarith only [hq,hd2]
  calc
    _ ≤ d^2 * ‖W‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg W)
    _ = d * |d-‖x-s • e‖| := by rw [← heq];ring
    _ ≤ _ := by
      rw [← hre]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)

private lemma shift_difference {e w v : E} (he : ‖e‖ = 1)
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    {s p : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1) :
    (1-p)*‖NormedSpace.normalize (w-s • e) - NormedSpace.normalize (v-s • e) - (w-v)‖ ≤
      2*s*‖w-v‖ := by
  let u := NormedSpace.normalize (w-s • e)
  let t := NormedSpace.normalize (v-s • e)
  let a := ‖w-s • e‖
  let b := ‖v-s • e‖
  obtain ⟨la,sa,qa⟩ := side_bounds he hw hs
  obtain ⟨lb,_,qb⟩ := side_bounds he hv hs
  have ha : 1-p ≤ a := le_trans (by linarith) la
  have hb : 1-p ≤ b := le_trans (by linarith) lb
  have hp' : 0 < 1-p := by linarith
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp (hp'.trans_le ha))
  have ht : ‖t‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp (hp'.trans_le hb))
  have hid : a • u - b • t = w-v := by
    dsimp only [a,b,u,t]
    rw [NormedSpace.norm_smul_normalize,NormedSpace.norm_smul_normalize]
    module
  have lip : (1-p)*‖u-t‖ ≤ ‖w-v‖ := by
    have eq : ‖w-v‖^2 = (a-b)^2 + a*b*‖u-t‖^2 := by
      rw [← hid, norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
        Real.norm_of_nonneg (hp'.le.trans ha), Real.norm_of_nonneg (hp'.le.trans hb),
        hu,ht,real_inner_smul_left,real_inner_smul_right]
      ring
    have hab := mul_le_mul ha hb hp'.le (hp'.le.trans ha)
    have sq : ((1-p)*‖u-t‖)^2 ≤ ‖w-v‖^2 := by
      linarith only [eq,sq_nonneg (a-b),mul_le_mul_of_nonneg_right hab (sq_nonneg ‖u-t‖)]
    nlinarith only [sq, norm_nonneg (w-v)]
  have diff : (1-p)*|b-a| ≤ s*‖w-v‖ := by
    have eq : (a+b)*|b-a| = 2*s*|⟪w-v,e⟫| := by
      rw [← abs_of_nonneg (show 0 ≤ a+b by linarith),← abs_mul,
        ← abs_of_nonneg (show 0 ≤ 2*s by linarith),← abs_mul, inner_sub_left]
      congr 1
      dsimp only [a,b]
      linarith only [qa,qb]
    have h := abs_real_inner_le_norm (w-v) e
    rw [he,mul_one] at h
    linarith only [eq,mul_le_mul_of_nonneg_left h hs,
      mul_le_mul_of_nonneg_right (add_le_add ha hb) (abs_nonneg (b-a))]
  have step : ‖u-t-(w-v)‖ ≤ s*‖u-t‖ + |b-a| := by
    rw [← hid,show u-t-(a • u-b • t) = (1-a) • (u-t) + (b-a) • t by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,ht,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right sa (norm_nonneg _)) le_rfl
  change (1-p) * ‖u-t-(w-v)‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_left step hp'.le,
    mul_le_mul_of_nonneg_left lip hs,diff]

private lemma base_error (b : E) {p s d : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1)
    (hd : 0 < d) (hd2 : d^2 = 1 - 2*s*p + s^2) :
    (1-p)*‖b-d⁻¹ • b‖ ≤ s * ‖b‖ := by
  have hh : d ≤ 1 := by
    nlinarith only [hd2,mul_nonneg hs (show 0 ≤ 2*p-s by linarith)]
  have hl : 1-s ≤ d := by
    nlinarith only [hd2, hd, mul_nonneg hs (sub_nonneg.mpr hp.le), hs,hsp,hp]
  have h : d * ‖b-d⁻¹ • b‖ ≤ s*‖b‖ := by
    rw [show d * ‖b-d⁻¹ • b‖ = ‖d • (b-d⁻¹ • b)‖ by
      rw [norm_smul,Real.norm_of_nonneg hd.le], smul_sub, smul_smul, mul_inv_cancel₀ hd.ne',
      one_smul, show d • b - b = (d-1) • b by module,norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hh)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (show 1-p ≤ d by linarith) (norm_nonneg _)).trans h

private lemma decompose (e x y z w : E) {s p d a : ℝ} (hd : 0 < d)
    (h : d * (a*s+2*(p-s)) = 2*(p-s)) (v : x+y+(z+w) = (2*p) • e) :
    let N := fun u : E => NormedSpace.normalize (u-s • e)
    N x + N y + N z + N w - (2*(p-s)) • e =
      (a*s) • e + (N z + N (-z)) + (N x - d⁻¹ • (x-s • e)) +
      (N y - d⁻¹ • (y-s • e)) +
      (N w - N (-z) - (z+w)) + ((z+w)-d⁻¹ • (z+w)) := by
  have hi : d⁻¹ * (2*(p-s)) = a*s+2*(p-s) := by
    have ht := congrArg (fun c : ℝ => d⁻¹ * c) h
    change d⁻¹ * (d * (a*s+2*(p-s))) = d⁻¹ * (2*(p-s)) at ht
    rw [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] at ht
    exact ht.symm
  have hv : d⁻¹ • ((x-s • e)+(y-s • e)+(z+w)) = (a*s+2*(p-s)) • e := by
    rw [show (x-s • e)+(y-s • e)+(z+w) = x+y+(z+w)-(2*s) • e by module,
      v,show (2*p) • e-(2*s) • e = (2*(p-s)) • e by module,smul_smul,hi]
  have ha : (a*s) • e = d⁻¹ • ((x-s • e)+(y-s • e)+(z+w)) - (2*(p-s)) • e := by
    rw [hv];module
  dsimp only
  rw [ha]
  module

omit [InnerProductSpace ℝ E] in
private lemma sum_error (r x y z w : E) {p s D A B m : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hm : m ≤ 4)
    (hR : ‖r‖^2 + m*s^2 ≤ 4*s^2)
    (hD : 4*(2+3*p)*D < p*(1-p)*m)
    (hxy : p*(A+B) ≤ D)
    (hx : (1-p)*‖x‖ ≤ 2*s*A) (hy : (1-p)*‖y‖ ≤ 2*s*B)
    (hz : (1-p)*‖z‖ ≤ 2*s*D) (hw : (1-p)*‖w‖ ≤ s*D) :
    ‖r+x+y+z+w‖ < 2*s := by
  have h : ‖r‖ ≤ (2-m/4)*s := by
    have h0 := mul_nonneg (show 0 ≤ 2-m/4 by linarith) hs.le
    have h1 : ‖r‖^2 ≤ ((2-m/4)*s)^2 := by linarith only [hR,sq_nonneg (m*s)]
    nlinarith only [h0, h1, norm_nonneg r]
  have e : ‖r+x+y+z+w‖ ≤ ‖r‖ + ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
    linarith only [norm_add_le r x,norm_add_le (r+x) y,norm_add_le (r+x+y) z,
      norm_add_le (r+x+y+z) w]
  have pp := mul_pos hp (sub_pos.mpr hp')
  apply lt_of_mul_lt_mul_left _ pp.le
  linarith only [mul_le_mul_of_nonneg_left e pp.le,
    mul_le_mul_of_nonneg_left h pp.le, mul_lt_mul_of_pos_left hD hs,
    mul_le_mul_of_nonneg_left hxy hs.le,
    mul_le_mul_of_nonneg_left hx hp.le, mul_le_mul_of_nonneg_left hy hp.le,
    mul_le_mul_of_nonneg_left hz hp.le, mul_le_mul_of_nonneg_left hw hp.le]

/-- A full-segment open stability region for four sites, without assuming an
antipodal pair or even a condition on their convex hull. -/
theorem near_antipodal (e x y z w : E) (p s : ℝ)
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hv : x+y+(z+w) = (2*p) • e) (hs : 0 < s) (hsp : s ≤ p) (hp : p < 1)
    (hclose : 4*(2+3*p)*‖z+w‖ < p*(1-p)*min (4*(1-p^4)) (2*p^2)) :
    let N := fun u : E => NormedSpace.normalize (u-s • e)
    ‖N x + N y + N z + N w - (2*(p-s)) • e‖ < 2*s := by
  have pp := hs.trans_le hsp
  let d := Real.sqrt (1-2*s*p+s^2)
  have pos : 0 < 1-2*s*p+s^2 := by
    nlinarith only [sub_pos.mpr hp, mul_pos pp (sub_pos.mpr hp),sq_nonneg (p-s)]
  have hd : 0 < d := Real.sqrt_pos.mpr pos
  have hd2 : d^2 = 1-2*s*p+s^2 := Real.sq_sqrt pos.le
  obtain ⟨a,ha,hb,hc⟩ := coefficient hs.le hsp hp hd.le hd2
  obtain ⟨hH,hI⟩ := antipodal hs.le (lt_of_le_of_lt hsp hp) he hz
  have hR := combine hs.le hsp hp ha hb he hH hI
  have hm : min (4*(1-p^4)) (2*p^2) ≤ 4 :=
    (min_le_left _ _).trans (by linarith only [pow_nonneg pp.le 4])
  have shift := shift_difference he hw (show ‖-z‖ = 1 by rw [norm_neg,hz]) hs.le hsp hp
  rw [sub_neg_eq_add,add_comm w z] at shift
  dsimp only
  rw [decompose e x y z w hd hc hv]
  exact sum_error _ _ _ _ _ pp hp hs hm hR hclose (axial_control he hx hy pp.le hp hv)
    (scale_error he hx hs.le hsp hp hd hd2) (scale_error he hy hs.le hsp hp hd hd2)
    shift (base_error (z+w) hs.le hsp hp hd hd2)

end FourPointWeber
