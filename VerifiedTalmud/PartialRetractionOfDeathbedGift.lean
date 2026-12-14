import VerifiedTalmud.Catalog
/-! 148b:11–12. If a partial retraction is a retraction of the whole, the first recipient loses everything and the second acquires; otherwise the gift would be a division. The first flag is a partial retraction; the second that a partial retraction counts as a full one. The halakha is that a partial retraction is a retraction of the whole gift, so after any retraction the first recipient keeps nothing. -/
namespace Talmud.PartialRetractionOfDeathbedGift
open Catalog

def paragraph11 : List String := ["א\"ל", "רב", "יימר", "לרב", "אשי", "ותהוי", "נמי", "בשעמד", "אי", "אמרת", "בשלמא", "חזרה", "במקצת", "הויא", "חזרה", "בכולה", "היינו", "דשני", "מיהת", "קנה", "אלא", "אי", "אמרת", "חזרה", "במקצת", "לא", "הויא", "חזרה", "בכולה", "ניהוי", "כמחלק", "ולחד", "מינייהו", "לא", "ליקנו"]
def paragraph12 : List String := ["והלכתא", "חזרה", "במקצת", "הויא", "חזרה", "בכולה", "רישא", "משכחת", "לה", "בין", "שמת", "בין", "שעמד", "סיפא", "לא", "משכחת", "לה", "אלא", "כשעמד"]

def words : List String := paragraph11 ++ paragraph12
abbrev firstKeeps (retractedPart partialIsWhole : Bool) := !(retractedPart && partialIsWhole)

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 1).take 2 = ["רב", "יימר"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 12 = ["אי", "אמרת", "בשלמא", "חזרה", "במקצת", "הויא", "חזרה", "בכולה", "היינו", "דשני", "מיהת", "קנה"]) ∧
    (firstKeeps true true = false ∧ firstKeeps false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 35).take 6 = ["והלכתא", "חזרה", "במקצת", "הויא", "חזרה", "בכולה"]) ∧
    (firstKeeps r true = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PartialRetractionOfDeathbedGift
