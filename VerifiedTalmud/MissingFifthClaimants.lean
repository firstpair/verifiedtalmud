import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:2:6. Rabbi Yohanan distinguishes dedication from second tithe when the additional fifth is omitted.
MODEL: Given full principal and no other defect, use the passage’s claimant distinction as the explanation. Effectiveness need not cancel what remains owed.
-/
namespace Talmud.MissingFifthClaimants
open Catalog

def test (v : Person) (c f p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (p ∧ (f ∨ c))

theorem criterion (f p : Prop) :
    test «rabbi-yochanan-b-napacha» True f p ∧ ¬test «rabbi-yochanan-b-napacha» False f p ↔ p ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (c f p : Prop) (q : test «rabbi-yochanan-b-napacha» c f p) :
    test «rabbi-yochanan-b-napacha» False f p ∧ test «rabbi-yochanan-b-napacha» c False p ↔ c ∧ f := by
  simp [test] at * <;> grind

end Talmud.MissingFifthClaimants
