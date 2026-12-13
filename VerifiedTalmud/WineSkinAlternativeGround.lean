import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 14b:1. The objection to Rabbi Meir cites possible bursting rather than necessarily rejecting retroactive designation.
MODEL: Compare two possible grounds for refusal, rejection of later designation and concern about physical loss. This formalizes the evidentiary limit of that disagreement.
-/
namespace Talmud.WineSkinAlternativeGround
open Catalog

def test (v : Person) (d f x : Prop) := v=«rabbi-meir» ∧ ((x ↔ ¬d ∨ f))

theorem criterion (f : Prop) :
    test «rabbi-meir» True f True ∧ test «rabbi-meir» False f True ↔ f := by
  simp [test] at * <;> grind

theorem boundary (d x : Prop) (q : test «rabbi-meir» d False x) :
    (x ↔ ¬d) ∧ ¬test «rabbi-meir» (¬d) False x := by
  simp [test] at * <;> grind

end Talmud.WineSkinAlternativeGround
