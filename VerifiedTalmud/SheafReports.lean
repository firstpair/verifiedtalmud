import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 6:2:4. Ilai reports Joshua and Eliezer separately. Compare the different wording at 6:2:1.
MODEL: Distinguish a merely adjacent sheaf from one picked up and placed there. Preserve the reversed assignments.
-/
namespace Talmud.SheafReports
open Catalog

def adjacent (teacher : Person) (shammai : Prop) :=
  teacher = «rabbi-eliezer-b-hyrcanus» ∨ shammai

def eliezer (teacher : Person) (placed shammai : Prop) :=
  teacher = «rabbi-eliezer-b-hyrcanus» ∧ (placed → ¬ shammai)

theorem hearing (s : Prop) :
    (adjacent «rabbi-yehoshua-b-hananyah» s ↔ adjacent «rabbi-eliezer-b-hyrcanus» s) ↔ s := by
  simp [adjacent, «rabbi-yehoshua-b-hananyah», «rabbi-eliezer-b-hyrcanus»]

theorem placement (p : Prop) :
    (eliezer «rabbi-eliezer-b-hyrcanus» p True ↔ eliezer «rabbi-eliezer-b-hyrcanus» p False)
      ↔ ¬ p := by
  simp [eliezer]

theorem followsOpening (p : Prop) :
    (∀ s, eliezer «rabbi-eliezer-b-hyrcanus» p s ↔ ¬ s) ↔ p := by
  constructor
  · intro h; simpa [eliezer] using h True
  · intro h; simp [eliezer,h]

end Talmud.SheafReports
