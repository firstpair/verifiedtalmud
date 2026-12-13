import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 74a:11-13. The discussion asks whether Rabbi Meir’s requirement after emergence settles the in-utero case.
MODEL: Represent the two candidate scopes by an emergence requirement and an independent route through the mother. Test whether permission follows from either route, with neither reading chosen.
-/
namespace Talmud.PriorEmergenceDilemma
open Catalog

def test (v : Person) (e m s : Prop) := v=«rabbi-meir» ∧ (m ∨ (e ∨ ¬s))

theorem criterion (e m : Prop) :
    test «rabbi-meir» e m False ∧ ¬test «rabbi-meir» e m True ↔ ¬e ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (m s : Prop) :
    test «rabbi-meir» True m s ∧ ¬test «rabbi-meir» False m s ↔ s ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.PriorEmergenceDilemma
