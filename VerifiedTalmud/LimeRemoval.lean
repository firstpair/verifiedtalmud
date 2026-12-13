import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 1:7:6. Two initially unattributed reports differ over which timing is disputed. Johanan's account considers temporary disfigurement significant for Judah.
MODEL: true denotes the first report, assigning the disagreement to removal during the festival. Distinguish Judah's refusal from the other view's permission.
-/
namespace Talmud.LimeRemoval
open Catalog

def permits (v : Person) (first during : Prop) :=
  v = «rabbi-yehudah-b-ilai» ∧ ¬first ∧ during
def other (first during : Prop) := ¬first ∨ during

theorem locate (a t : Prop) :
    (other a t ∧ ¬permits «rabbi-yehudah-b-ilai» a t) ↔ (a ↔ t) := by
  simp [other,permits]
  grind

def temporaryCounts (v : Person) (first : Prop) :=
  v = «rabbi-yochanan-b-napacha» ∧ ¬permits «rabbi-yehudah-b-ilai» first True

theorem reconstruction (a : Prop) :
    temporaryCounts «rabbi-yochanan-b-napacha» a ↔
      (¬other a False ∧ other a True ∧ ∀ t, ¬permits «rabbi-yehudah-b-ilai» a t) := by
  simp [temporaryCounts,other,permits]
  grind

theorem lateOnly (first : Prop) :
    ¬permits «rabbi-yehudah-b-ilai» first False ∧ (other first False ↔ ¬first) := by
  simp [permits,other]

end Talmud.LimeRemoval
