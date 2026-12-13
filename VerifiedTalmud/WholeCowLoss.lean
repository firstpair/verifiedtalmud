import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 47a:4-7. Rava values the offspring with the cow. Rav Ashi answers that the pregnant cow was the unit damaged.
MODEL: Hold the post-event cow value fixed. Joint valuation is bounded below by residual value and above by the sum of standalone valuations, assumed rather than proved.
-/
namespace Talmud.WholeCowLoss
open Catalog

def loss (v : Person) (joint residual x : Nat) :=
  v=«rava» ∧ x+residual=joint

theorem excess (j r c f x : Nat) (h : loss «rava» j r x) (hr : r≤c) (hj : j≤c+f) :
    c-r+f=x+(c+f-j) ∧ (x<c-r+f ↔ j<c+f) := by
  unfold loss at h; omega

theorem intermediate (j r k x y z : Nat) (a : loss «rava» j r x) (b : loss «rava» j k y) (c : loss «rava» k r z) :
    x=y+z := by
  unfold loss at *; omega

end Talmud.WholeCowLoss
