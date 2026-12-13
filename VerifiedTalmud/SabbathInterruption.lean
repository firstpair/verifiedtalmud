import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 100a:7-10. Shmuel’s covering and kiddush position is contrasted with interruption and continuation.
MODEL: Distinguish the pause for kiddush from clearing the table as in the English explanation. These are profiles for this meal only.
-/
namespace Talmud.SabbathInterruption
open Catalog

def test (v : Person) (pause clear : Prop) := (v=«shmuel-(amora)» ∧ pause ∧ ¬clear) ∨ (v=«rabbi-yehudah-b-ilai» ∧ pause ∧ clear) ∨ (v=«rabbi-yose-b-chalafta» ∧ ¬pause ∧ ¬clear)

theorem possible (p c : Prop) :
    test «shmuel-(amora)» p c ∨ test «rabbi-yehudah-b-ilai» p c ∨ test «rabbi-yose-b-chalafta» p c ↔ (c → p) := by
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem uniqueMiddle (p c : Prop) :
    test «shmuel-(amora)» p c ↔ ¬test «rabbi-yehudah-b-ilai» p c ∧ ¬test «rabbi-yose-b-chalafta» p c ∧ (c → p) := by
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.SabbathInterruption
