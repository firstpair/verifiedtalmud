import VerifiedTalmud.Catalog
/-! 70a:12. Identify comfort first and recompense second, both before the Proverbs citation. Under the exposition the perishing correspond to the wicked and the bitter of soul to mourners. The verse puts the former first. -/
namespace Talmud.HanansTwoPurposesAndTheOrderOfProverbs
open Catalog

def words : List String := ["א\"ר", "חנן", "לא", "נברא", "יין", "בעולם", "אלא", "לנחם", "אבלים", "ולשלם", "שכר", "לרשעים", "שנא'", "(משלי", "לא,", "ו)", "תנו", "שכר", "לאובד", "ויין", "למרי", "נפש"]

abbrev order64 (a b : String) := words.idxOf a < words.idxOf b ∧ words.idxOf b < words.length

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan» then decide ((words.drop 1).take 1 = ["חנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanan» = true ∧
     (words.drop 2).take 10 = ["לא", "נברא", "יין", "בעולם", "אלא", "לנחם", "אבלים", "ולשלם", "שכר", "לרשעים"]) ∧
    (order64 "אבלים" "לרשעים" ∧ order64 "לרשעים" "(משלי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hanan» = true ∧
     (words.drop 16).take 6 = ["תנו", "שכר", "לאובד", "ויין", "למרי", "נפש"]) ∧
    (order64 "לאובד" "למרי" ∧ order64 "למרי" "נפש") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HanansTwoPurposesAndTheOrderOfProverbs
