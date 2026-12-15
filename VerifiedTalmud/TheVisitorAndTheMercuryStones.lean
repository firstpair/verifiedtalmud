import VerifiedTalmud.Catalog
/-! 50a:12. Use the established catalog key for Rav Yosef bar Abba and distinguish the visitor Rabba bar Yirmeya. Identify paths and theaters from the final tokens. The ruling continues beyond this paragraph. -/
namespace Talmud.TheVisitorAndTheMercuryStones
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "בר", "אבא", "איקלע", "רבה", "בר", "ירמיה", "לאתרין", "ואתא", "ואייתי", "מתניתא", "בידיה", "עובד", "כוכבים", "שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וטרטיאות"]

abbrev chain (reporter visitor : Person) := reporter = «rebbi-yose-b-rebbi-abba» ∧ visitor = «rabba-bar-yirmeya»
abbrev destinations := (words.drop 22).take 2

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbi-abba» then decide ((words.drop 1).take 4 = ["רב", "יוסף", "בר", "אבא"]) else
  if p = «rabba-bar-yirmeya» then decide ((words.drop 6).take 3 = ["רבה", "בר", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbi-abba» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     (words.drop 5).take 5 = ["איקלע", "רבה", "בר", "ירמיה", "לאתרין"] ∧
     (words.drop 11).take 3 = ["ואייתי", "מתניתא", "בידיה"]) ∧
    (chain «rebbi-yose-b-rebbi-abba» «rabba-bar-yirmeya» ∧ ¬ chain «rabba-bar-yirmeya» «rebbi-yose-b-rebbi-abba») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbi-abba» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     (words.drop 16).take 8 = ["שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וטרטיאות"]) ∧
    (destinations = ["דרכים", "וטרטיאות"] ∧ words.length = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVisitorAndTheMercuryStones
