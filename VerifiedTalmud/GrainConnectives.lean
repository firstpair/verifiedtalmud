import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 5:4:5. Hinena's interpretation of Meir and Yehuda, contrasted with the earlier proposal of reversed classifications.
MODEL: Test presence of detail in a three-grain enumeration.
-/
namespace Talmud.GrainConnectives
open Catalog

def detail (v : Person) (andWord : Prop) :=
  v = «rabbi-meir» ∨ andWord

theorem subset (w : Prop) :
    detail «rabbi-yehudah-b-ilai» w → detail «rabbi-meir» w := by
  simp [detail]

theorem differs (w : Prop) :
    (detail «rabbi-meir» w ∧ ¬ detail «rabbi-yehudah-b-ilai» w) ↔ ¬ w := by
  simp [detail, «rabbi-meir», «rabbi-yehudah-b-ilai»]

theorem reversalFails :
    ¬ ∀ w, detail «rabbi-meir» w ↔ ¬ detail «rabbi-yehudah-b-ilai» w := by
  intro h
  simpa [detail] using h True

end Talmud.GrainConnectives
