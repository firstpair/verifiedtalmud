import VerifiedTalmud.Catalog
/-! 166b:6–7. Restrict the corruption model to deletion of the descending stroke. A visible kuf requires an original kuf. An intact samekh and a damaged kuf share the lower reading. Leave the legal weight of possible damage unresolved. -/
namespace Talmud.PappasCupAndTheMissingStroke
open Catalog

def paragraph6 : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "ספל", "מלמעלה", "וקפל", "מלמטה", "הכל", "הולך", "אחר", "התחתון"]
def paragraph7 : List String := ["בעי", "רב", "פפא", "קפל", "מלמעלה", "וספל", "מלמטה", "מאי", "מי", "חיישינן", "לזבוב", "או", "לא", "תיקו"]

def words : List String := paragraph6 ++ paragraph7
abbrev visibleKuf (originalKuf strokeLost : Bool) := originalKuf && !strokeLost

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (lost : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 13 = ["אמר", "רב", "פפא", "פשיטא", "לי", "ספל", "מלמעלה", "וקפל", "מלמטה", "הכל", "הולך", "אחר", "התחתון"]) ∧
    (visibleKuf false lost = false) := by
  refine ⟨by decide, ?_⟩
  cases lost <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 8 = ["בעי", "רב", "פפא", "קפל", "מלמעלה", "וספל", "מלמטה", "מאי"] ∧
     (words.drop 21).take 6 = ["מי", "חיישינן", "לזבוב", "או", "לא", "תיקו"]) ∧
    (visibleKuf false false = visibleKuf true true ∧ visibleKuf true false ≠ visibleKuf true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasCupAndTheMissingStroke
