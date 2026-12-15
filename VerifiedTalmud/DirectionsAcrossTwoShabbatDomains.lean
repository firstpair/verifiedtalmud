import VerifiedTalmud.Catalog
/-! 2b:13–14. Encode the acting party’s side and the direction separately. Every outward code differs from every inward one. Use one bit for each of the two domains and one for the direction. Compare any two cases for equality. -/
namespace Talmud.DirectionsAcrossTwoShabbatDomains
open Catalog

def paragraph13 : List String := ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דקתני", "יציאות", "וקא", "מפרש", "הכנסה", "לאלתר", "ש\"מ"]
def paragraph14 : List String := ["רבא", "אמר", "רשויו'", "קתני", "רשויו'", "שבת", "שתים:"]

def words : List String := paragraph13 ++ paragraph14
abbrev caseNumber (inside inward : Bool) : Nat := (if inside then 2 else 0) + (if inward then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 11 = ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דקתני", "יציאות", "וקא", "מפרש", "הכנסה", "לאלתר"]) ∧
    (caseNumber a false ≠ caseNumber b true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["רבא", "אמר", "רשויו'", "קתני", "רשויו'", "שבת", "שתים:"]) ∧
    (caseNumber a b = caseNumber c d ↔ a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.DirectionsAcrossTwoShabbatDomains
