import VerifiedTalmud.Catalog

namespace Talmud.SharedPotPropagation
open Catalog

/- SOURCE: Chullin 108a:6.
MODELING: Assume the affected piece remains with all others of its kind as in the English exposition of Rav. Count one directly affected portion and all derivative prohibitions separately. -/

def account (p : Person) (pieces : Nat) (rest : Nat) (blocked : Nat) := p=rav ∧ pieces=rest+1 ∧ blocked=1+rest

theorem expansionOverTheFirstPiece (pieces : Nat) (rest : Nat) (blocked : Nat) : account rav pieces rest blocked → (1<blocked ↔ 2≤pieces) := by
  unfold account at *
  grind

theorem dominantDerivativeEffect (pieces : Nat) (rest : Nat) (blocked : Nat) : account rav pieces rest blocked → 3≤pieces → 2*rest>blocked ∧ blocked-rest=1 := by
  unfold account at *
  grind

end Talmud.SharedPotPropagation
