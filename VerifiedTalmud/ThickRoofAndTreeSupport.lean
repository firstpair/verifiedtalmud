import VerifiedTalmud.Catalog
/-! 22b:8–10. Consider only the thick-roof question. Both schools allow the absence of visible stars. In the stronger case where even points of sunlight are absent, Beit Shammai and Beit Hillel differ. Keep structural validity separate from access. Assume the listed walls form a valid enclosure and independent walls remain standing if the tree is removed. A wagon or boat supplies an independent base, unlike the stated camel case. -/
namespace Talmud.ThickRoofAndTreeSupport
open Catalog

def paragraph8 : List String := ["מעובה", "כמין", "בית:", "ת\"ר", "המעובה", "כמין", "בית", "אע\"פ", "שאין", "הכוכבים", "נראין", "מתוכה", "כשרה", "אין", "כוכבי", "חמה", "נראין", "מתוכה", "בית", "שמאי", "פוסלין", "ובית", "הלל", "מכשירין:"]
def paragraph9 : List String := ["מתני׳", "העושה", "סוכתו", "בראש", "העגלה", "או", "בראש", "הספינה", "כשרה", "ועולין", "לה", "ביום", "טוב", "בראש", "האילן", "או", "על", "גבי", "גמל", "כשרה", "ואין", "עולין", "לה", "בי\"ט"]
def paragraph10 : List String := ["שתים", "באילן", "ואחת", "בידי", "אדם", "או", "שתים", "בידי", "אדם", "ואחת", "באילן", "כשרה", "ואין", "עולין", "לה", "ביום", "טוב", "שלש", "בידי", "אדם", "ואחת", "באילן", "כשרה", "ועולין", "לה", "בי\"ט"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def context23ap1 : List String := ["זה", "הכלל", "כל", "שינטל", "האילן", "ויכולה", "לעמוד", "בפני", "עצמה", "כשרה", "ועולין", "לה", "ביום", "טוב:"]
def roof (hillel sun _stars : Bool) := hillel || sun
def access (independentWalls : Nat) (animalSupport : Bool) :=
  decide (3 ≤ independentWalls) && !animalSupport

theorem textualCase (s t : Bool) :
    ((words.drop 7).take 6 = ["אע\"פ", "שאין", "הכוכבים", "נראין", "מתוכה", "כשרה"] ∧
     (words.drop 13).take 5 = ["אין", "כוכבי", "חמה", "נראין", "מתוכה"]) ∧
    (roof true s t ≠ roof false s t ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (n : Nat) :
    ((words.drop 27).take 5 = ["בראש", "העגלה", "או", "בראש", "הספינה"] ∧
     (words.drop 37).take 6 = ["בראש", "האילן", "או", "על", "גבי", "גמל"] ∧
     (words.drop 65).take 5 = ["שלש", "בידי", "אדם", "ואחת", "באילן"]) ∧
    (((context23ap1.drop 2).take 7 = ["כל", "שינטל", "האילן", "ויכולה", "לעמוד", "בפני", "עצמה"]) ∧ (access n false = true ↔ 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [access]

end Talmud.ThickRoofAndTreeSupport
