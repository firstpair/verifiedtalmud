import VerifiedTalmud.Catalog
/-! 8a:7. Hold the earlier two sightings fixed. Qualifying means the new episode otherwise suffices for an offering. Limit the implication to the two times distinguished by this reading of the baraita. -/
namespace Talmud.InterruptionOnTheSeventhDay
open Catalog

def words : List String := ["זב", "בעל", "ב'", "ראיות", "מאי", "למימרא", "הא", "קמ\"ל", "דוקא", "ראה", "בליל", "ח'", "אבל", "ביממא", "דז'", "לא", "קסבר", "כל", "ראייה", "שסותרת", "אין", "מביאה", "לידי", "קרבן"]

abbrev cancels (eighthNight : Bool) := !eighthNight
abbrev newOffering (qualifying eighthNight : Bool) := qualifying && !cancels eighthNight

theorem textualCase (q : Bool) :
    ((words.drop 8).take 8 = ["דוקא", "ראה", "בליל", "ח'", "אבל", "ביממא", "דז'", "לא"]) ∧
    (newOffering q true ≠ newOffering q false ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q n : Bool) :
    ((words.drop 17).take 7 = ["כל", "ראייה", "שסותרת", "אין", "מביאה", "לידי", "קרבן"]) ∧
    (¬ (cancels n = true ∧ newOffering q n = true)) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases n <;> decide

end Talmud.InterruptionOnTheSeventhDay
