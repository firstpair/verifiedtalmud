import VerifiedTalmud.Catalog
/-! 53a:2–4. The count is of bones from the spine or the skull. Measure in quarter-kavs. The passage suggests the Rabbis may already agree at one quarter. -/
namespace Talmud.ShammaiSingleBone
open Catalog

def paragraph2 : List String := ["ת\"ש", "שמאי", "אומר", "עצם", "אחד", "מן", "שדרה", "או", "מן", "גולגולת", "שאני", "שמאי", "דמחמיר", "טפי"]
def paragraph3 : List String := ["ליפשוט", "מינה", "טעמא", "דשמאי", "דמחמי'", "הא", "לרבנן", "עד", "דאיכא", "חצי", "קב", "עצמו'"]
def paragraph4 : List String := ["דילמא", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דשמאי", "אלא", "בעצם", "אחד", "אבל", "ברובע", "עצמות", "אפילו", "רבנן", "מודו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev shammaiImpure (bones : Nat) : Bool := decide (1 ≤ bones)

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 1).take 2 = ["שמאי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shammai» = true ∧
     (words.drop 1).take 9 = ["שמאי", "אומר", "עצם", "אחד", "מן", "שדרה", "או", "מן", "גולגולת"]) ∧
    (shammaiImpure 1 = true ∧ shammaiImpure 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h q : Nat) :
    (inPassage «shammai» = true ∧
     (words.drop 37).take 6 = ["אבל", "ברובע", "עצמות", "אפילו", "רבנן", "מודו"]) ∧
    (h = 2 * q → q = 1 → q < h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShammaiSingleBone
