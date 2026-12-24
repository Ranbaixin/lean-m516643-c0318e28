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

theorem antipodal_gap (e x y z : E) (p s : ℝ)
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x + y = (2*p) • e) (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1) :
    let N := fun u : E => NormedSpace.normalize (u-s • e)
    ‖N x + N y + N z + N (-z) - (2*(p-s)) • e‖^2 +
      min (4*(1-p^4)) (2*p^2)*s^2 ≤ 4*s^2 := by sorry

theorem near_antipodal (e x y z w : E) (p s : ℝ)
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hv : x+y+(z+w) = (2*p) • e) (hs : 0 < s) (hsp : s ≤ p) (hp : p < 1)
    (hclose : 4*(2+3*p)*‖z+w‖ < p*(1-p)*min (4*(1-p^4)) (2*p^2)) :
    let N := fun u : E => NormedSpace.normalize (u-s • e)
    ‖N x + N y + N z + N w - (2*(p-s)) • e‖ < 2*s := by sorry

end FourPointWeber
