import VerifiedTalmud.Catalog
/-! 115a:14–15. The objection relies on Rav Huna following his teacher Rav. Ḥanan the Wicked, the thief of the case, has no catalog entry. A thief from whom nothing can be collected is treated as unknown. -/
namespace Talmud.MarketRemedyAndKnownThief
open Catalog

def paragraph14 : List String := ["וסבר", "רב", "לא", "עשו", "בו", "תקנת", "השוק", "והא", "רב", "הונא", "תלמידיה", "דרב", "הוה", "וחנן", "בישא", "גנב", "גלימא", "וזבנה", "אתא", "לקמיה", "דרב", "הונא", "א\"ל", "לההוא", "גברא", "זיל", "שרי", "עביטך"]
def paragraph15 : List String := ["שאני", "חנן", "בישא", "כיון", "דליכא", "לאישתלומי", "מיניה", "כלא", "הוכר", "דמי"]

def words : List String := paragraph14 ++ paragraph15
abbrev teacherOf (p : Person) : Option Person := if p = «rav-huna» then some «rav» else none
abbrev marketRemedy (knownThief collectible : Bool) := !(knownThief && collectible)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["וסבר", "רב"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 3 = ["רב", "הונא", "תלמידיה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 6 = ["והא", "רב", "הונא", "תלמידיה", "דרב", "הוה"]) ∧
    (teacherOf «rav-huna» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 31).take 7 = ["כיון", "דליכא", "לאישתלומי", "מיניה", "כלא", "הוכר", "דמי"]) ∧
    (marketRemedy true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MarketRemedyAndKnownThief
