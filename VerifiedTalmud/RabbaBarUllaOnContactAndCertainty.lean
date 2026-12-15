import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2b:6–8. Fix ordinary food prepared at the sacred purity standard as the comparison case and assume contact can be avoided. Limit the retrospective clause to sacred animals and vary the assertion of certainty about lack of contact. -/
namespace Talmud.RabbaBarUllaOnContactAndCertainty
open Catalog

def paragraph6 : List String := ["אמר", "רבה", "בר", "עולא", "הכי", "קתני", "הכל", "שוחטין", "ואפי'", "טמא", "בחולין", "טמא", "בחולין", "מאי", "למימרא", "בחולין", "שנעשו", "על", "טהרת", "הקדש", "וקסבר", "חולין", "שנעשו", "על", "טהרת", "הקדש", "כקדש", "דמו"]
def paragraph7 : List String := ["כיצד", "הוא", "עושה", "מביא", "סכין", "ארוכה", "ושוחט", "בה", "כדי", "שלא", "יגע", "בבשר"]
def paragraph8 : List String := ["ובמוקדשים", "לא", "ישחוט", "שמא", "יגע", "בבשר", "ואם", "שחט", "ואומר", "ברי", "לי", "שלא", "נגעתי", "שחיטתו", "כשרה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev initial (sacred avoidsContact : Bool) := !sacred && avoidsContact
abbrev acceptedAfter (sacred sure : Bool) := sacred && sure

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((words.drop 1).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבה", "בר", "עולא"] ∧
     (words.drop 15).take 5 = ["בחולין", "שנעשו", "על", "טהרת", "הקדש"] ∧
     (words.drop 36).take 4 = ["כדי", "שלא", "יגע", "בבשר"]) ∧
    (initial s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 40).take 6 = ["ובמוקדשים", "לא", "ישחוט", "שמא", "יגע", "בבשר"] ∧
     (words.drop 46).take 9 = ["ואם", "שחט", "ואומר", "ברי", "לי", "שלא", "נגעתי", "שחיטתו", "כשרה"]) ∧
    ((initial true true = false ∧ acceptedAfter true c = true) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbaBarUllaOnContactAndCertainty
