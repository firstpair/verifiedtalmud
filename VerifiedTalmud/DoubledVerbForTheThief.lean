import VerifiedTalmud.Catalog
/-! 64b:10. One verse for the thief, one for the false claim. What he derives from the doubled verb. -/
namespace Talmud.DoubledVerbForTheThief
open Catalog

def words : List String := ["ולמ\"ד", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "וגנב", "עצמו", "נפקא", "ליה", "מאם", "ימצא", "הגנב", "האי", "אם", "המצא", "תמצא", "מאי", "דריש", "ביה"]

abbrev verses2852 : List String := ["thief","false claim"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["ולמ\"ד", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב"]) ∧
    (verses2852.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["האי", "אם", "המצא", "תמצא", "מאי", "דריש", "ביה"]) ∧
    (verses2852.head? = some "thief") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubledVerbForTheThief
