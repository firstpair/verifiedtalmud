import VerifiedTalmud.Catalog

namespace Talmud.PersonalFoodShortfall
open Catalog

/- SOURCE: Ketubot 60b:13.
MODELING: Use Sheshet's allocation of the additional cost. Model exact coverage without surplus. -/

def account (p : Person) (agreed : Nat) (needed : Nat) (own : Nat) := p=«rav-sheshet» ∧ agreed<needed ∧ agreed+own=needed

theorem sizeOfTheSupplement (agreed : Nat) (needed : Nat) (own : Nat) : account «rav-sheshet» agreed needed own → own=needed-agreed ∧ 0<own := by
  unfold account at *
  grind

theorem changingTheAllowance (agreed : Nat) (needed : Nat) (own : Nat) : account «rav-sheshet» agreed needed own → ∀ a b : Nat, account «rav-sheshet» a needed b → a<agreed → own<b ∧ b-own=agreed-a := by
  unfold account at *
  grind

end Talmud.PersonalFoodShortfall
