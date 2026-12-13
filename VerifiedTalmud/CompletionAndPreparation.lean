import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 42b:2-3. Yoḥanan’s phylactery blessings prompt a comparison between a preparatory act and completion of the commandment.
MODEL: Contrast the proposed completion test for a Jewish performer with a rival rule using disqualification of a non-Jewish performer. Treat this as the local argument.
-/
namespace Talmud.CompletionAndPreparation
open Catalog

def test (v : Person) (rival completion restricted : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (rival ∧ restricted ∨ ¬rival ∧ completion)

theorem criterion (c r : Prop) :
    (test «rabbi-yochanan-b-napacha» True c r ↔ test «rabbi-yochanan-b-napacha» False c r) ↔ (c ↔ r) := by
  simp [test] at * <;> grind

theorem boundary (c r : Prop) :
    test «rabbi-yochanan-b-napacha» False c r ∧ ¬test «rabbi-yochanan-b-napacha» True c r ∧ test «rabbi-yochanan-b-napacha» True r c ∧ ¬test «rabbi-yochanan-b-napacha» False r c ↔ c ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.CompletionAndPreparation
