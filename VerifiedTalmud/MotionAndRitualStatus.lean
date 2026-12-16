import VerifiedTalmud.Catalog
/-! 21a:10. For the creatures described after decapitation, the fields record motion, life and impurity respectively. A moving yet lifeless example refutes the inference from motion alone to life. No impurity rule for the tail is inferred. -/
namespace Talmud.MotionAndRitualStatus
open Catalog

def words : List String := ["תנן", "התם", "הותזו", "ראשיהן", "אע\"פ", "שמפרכסין", "טמאים", "כזנב", "הלטאה", "שמפרכסת"]

abbrev status571 (moving : Bool) := (moving, false, true)

theorem textualCase (m : Bool) :
    ((words.drop 2).take 5 = ["הותזו", "ראשיהן", "אע\"פ", "שמפרכסין", "טמאים"]) ∧
    ((status571 m).2.2 = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 7).take 3 = ["כזנב", "הלטאה", "שמפרכסת"]) ∧
    ((status571 true).1 = true ∧ (status571 true).2.1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MotionAndRitualStatus
