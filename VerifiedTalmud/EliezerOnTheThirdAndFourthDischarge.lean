import VerifiedTalmud.Catalog
/-! 37a:9–10. At the third discharge he is examined; at the fourth he is not, as the examination concerns the offering. discharge numbers the discharge. The rule was said for the offering, not for the negation of the clean days, so for that purpose one may still examine. discharge numbers the discharge. -/
namespace Talmud.EliezerOnTheThirdAndFourthDischarge
open Catalog

def paragraph9 : List String := ["ת\"ש", "בשלישית", "רבי", "אליעזר", "אומר", "בודקין", "אותו", "ברביעית", "אין", "בודקין", "אותו", "לקרבן", "אמרתי", "ולא", "לסתירה"]
def paragraph10 : List String := ["אלא", "לר\"א", "תפשוט", "דדבר", "שאינו", "גורם", "סותר", "לרבנן", "מאי"]

def words : List String := paragraph9 ++ paragraph10
abbrev examined (discharge : Nat) (forOffering : Bool) : Bool := decide (discharge ≤ 3) || !forOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 10 = ["בשלישית", "רבי", "אליעזר", "אומר", "בודקין", "אותו", "ברביעית", "אין", "בודקין", "אותו"]) ∧
    (examined 3 true = true ∧ examined (4 + n) true = false) := by
  refine ⟨by decide, ?_⟩
  simp [examined]
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 4 = ["לקרבן", "אמרתי", "ולא", "לסתירה"]) ∧
    (examined (4 + n) false = true ∧ examined 2 true = true) := by
  refine ⟨by decide, ?_⟩
  simp [examined]

end Talmud.EliezerOnTheThirdAndFourthDischarge
