import VerifiedTalmud.Catalog

namespace Talmud.SixtyAppraisal
open Catalog

/- SOURCE: Bava Kamma 59a:2–3.
MODELING: Use the sixtyfold reading of the valuation despite its omission in the quotation. The affected plot is included in the area valued. Assume a nonnegative loss. -/

def valuation (plot : Nat) (leftArea : Nat) (total : Nat) (loss : Nat) (old : Nat) (newVal : Nat) := total=60*plot ∧ total=leftArea+plot ∧ newVal+loss=old

theorem undamagedArea (plot : Nat) (leftArea : Nat) (total : Nat) (loss : Nat) (old : Nat) (newVal : Nat) : valuation plot leftArea total loss old newVal → leftArea=59*plot ∧ total+plot=leftArea+2*plot := by
  unfold valuation at *
  grind

theorem noProportionality (plot : Nat) (leftArea : Nat) (total : Nat) (loss : Nat) (old : Nat) (newVal : Nat) : valuation plot leftArea total loss old newVal → 59*loss<newVal → 60*loss<old := by
  unfold valuation at *
  grind

end Talmud.SixtyAppraisal
