import VerifiedTalmud.Catalog

namespace Talmud.ReversalLoss
open Catalog

/- SOURCE: Bava Batra 84a:2.
MODELING: Scale Hisda’s six, five, three prices by a common positive factor. Contrast the seller’s initial shortfall with the buyer’s later economic loss without extending the legal ruling. -/

def prices (p : Person) (worth price later : Nat) :=
 p=«rav-chisda» ∧ 0<later ∧ 5*worth=6*price ∧ 5*later=3*price

theorem reverseLoss (x y z : Nat) (h : prices «rav-chisda» x y z) : z<y ∧ y<x := by
  unfold prices at *
  grind

theorem ratio (x y z : Nat) (h : prices «rav-chisda» x y z) : y-z=2*(x-y) := by
  unfold prices at *
  grind

end Talmud.ReversalLoss
