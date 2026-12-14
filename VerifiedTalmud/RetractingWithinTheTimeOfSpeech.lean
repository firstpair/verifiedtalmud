import VerifiedTalmud.Catalog
/-! 73b:4–5. The flags say he changed his mind within the time of speaking and that Rabbi Yosei’s rule applies. A change of mind after that time cannot undo the substitution. The change of mind came within the time of speaking, which counts as part of the statement on Rabbi Yosei’s rule. -/
namespace Talmud.RetractingWithinTheTimeOfSpeech
open Catalog

def paragraph4 : List String := ["והוינן", "בה", "נמלך", "פשיטא"]
def paragraph5 : List String := ["ואמר", "רב", "פפא", "נמלך", "בתוך", "כדי", "דיבור", "קאמרינן"]

def words : List String := paragraph4 ++ paragraph5
abbrev retractionCounts (withinSpeechTime yoseRule : Bool) : Bool := withinSpeechTime && yoseRule

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 4 = ["ואמר", "רב", "פפא", "נמלך"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 2 = ["נמלך", "פשיטא"]) ∧
    (retractionCounts false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 5 = ["נמלך", "בתוך", "כדי", "דיבור", "קאמרינן"]) ∧
    (retractionCounts true true = true ∧ retractionCounts true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetractingWithinTheTimeOfSpeech
