import VerifiedTalmud.Catalog

namespace Talmud.FixedAndVariableAwards
open Catalog

/- SOURCE: Arakhin 14b:22–23.
MODELING: Compare the proposed inclusive fifty sela with a separate award for each variable component. Use nonnegative valuations. -/

def inclusive (total : Nat) := total=50

def separate (shame : Nat) (loss : Nat) (total : Nat) := total=50+shame+loss

theorem distinguishingClaims (shame : Nat) (loss : Nat) (total : Nat) : separate shame loss total → (inclusive total ↔ shame=0 ∧ loss=0) := by
  unfold inclusive separate at *
  grind

theorem equalTotals (shame : Nat) (loss : Nat) (total : Nat) : separate shame loss total → ∀ s l : Nat, separate s l total → loss<l → s<shame ∧ shame-s=l-loss := by
  unfold separate at *
  grind

end Talmud.FixedAndVariableAwards
