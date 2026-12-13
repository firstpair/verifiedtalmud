import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 3:1:3. Two reports in Rabbi Yohanan’s name identify delivery of a key and storage of produce as acquisition acts.
MODEL: Test the disjunction of reported sufficient acts with the stated qualification that the produce be suited to storage. This need not exhaust possible acquisitions.
-/
namespace Talmud.HouseKeyStorage
open Catalog

def test (v : Person) (k p s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (k ∨ (p ∧ s))

theorem criterion (k p : Prop) :
    test «rabbi-yochanan-b-napacha» k p True ∧ ¬test «rabbi-yochanan-b-napacha» k p False ↔ ¬k ∧ p := by
  simp [test] at * <;> grind

theorem boundary (p s : Prop) :
    test «rabbi-yochanan-b-napacha» True p s ∧ ¬test «rabbi-yochanan-b-napacha» False p s ↔ ¬p ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.HouseKeyStorage
