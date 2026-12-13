import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 45b:5-8. Rava assigns the guilt-offering alternative to the impure nazirite.
MODEL: Model the stated pure case with peace or sin offering and the added impure case with guilt offering only. The flags indicate alternatives available. No ruling on unmentioned combinations.
-/
namespace Talmud.NazirGuiltPotScope
open Catalog

def test (v : Person) (t p s g : Prop) := v=«rava» ∧ ((¬t ∧ (p ∨ s) ∨ t ∧ g))

theorem criterion (p s g : Prop) :
    (test «rava» True p s g ∧ test «rava» False p s g) ↔ g ∧ (p ∨ s) := by
  simp [test] at * <;> grind

theorem boundary (t p s : Prop) :
    test «rava» t p s True ∧ ¬test «rava» t p s False ↔ t := by
  simp [test] at * <;> grind

end Talmud.NazirGuiltPotScope
