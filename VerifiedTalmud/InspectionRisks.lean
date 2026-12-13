import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 56a:7-8. The two examiners object to opposite risks. The report leaves the attribution of the methods unordered.
MODEL: Compare two people assigned opposite methods. Do not infer which person used which method. The variable records one possible assignment.
-/
namespace Talmud.InspectionRisks
open Catalog

def test (v : Person) (firstStrict : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ firstStrict) ∨ (v=«rabbi-nehemiyah» ∧ ¬firstStrict)

theorem invariant (s : Prop) :
    (test «rabbi-yehudah-b-ilai» s ↔ ¬test «rabbi-nehemiyah» s) ∧ (test «rabbi-nehemiyah» s ↔ test «rabbi-yehudah-b-ilai» (¬s)) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

theorem anonymous :
    ¬∃ p : Prop, ∀ s, (test «rabbi-yehudah-b-ilai» s ↔ p) := by
  rintro ⟨p,h⟩; have a:=h True; have b:=h False; simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at a b; contradiction

end Talmud.InspectionRisks
