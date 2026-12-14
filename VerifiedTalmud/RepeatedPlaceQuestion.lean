import VerifiedTalmud.Catalog
/-! 72b:11–12. Count consecutive matches after normalizing Hebrew letters. Compare their starting token indices in the combined passage. -/
namespace Talmud.RepeatedPlaceQuestion
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "(שמות", "כב,", "א)", "מחתרת", "אין", "לי", "אלא", "מחתרת", "גגו", "חצירו", "וקרפיפו", "מנין", "ת\"ל", "(שמות", "כב,", "א)", "ימצא", "הגנב", "מ\"מ", "אם", "כן", "מה", "ת\"ל", "מחתרת", "מפני", "שרוב", "גנבים", "מצויין", "במחתרת"]
def paragraph12 : List String := ["תניא", "אידך", "מחתרת", "אין", "לי", "אלא", "מחתרת", "גגו", "חצירו", "וקרפיפו", "מנין", "תלמוד", "לומר", "ימצא", "הגנב", "מ\"מ", "א\"כ", "מה", "תלמוד", "לומר", "מחתרת", "מחתרתו", "זו", "היא", "התראתו"]

def words : List String := paragraph11 ++ paragraph12
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 10).take 4 = ["גגו", "חצירו", "וקרפיפו", "מנין"]) ∧
    (formula.length = 4 ∧ hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 2 = ["ימצא", "הגנב"]) ∧
    ((hits[0]?.getD 0) + formula.length ≤ (hits[1]?.getD 0)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedPlaceQuestion
