import VerifiedTalmud.Catalog
/-! 70a:12. Count the two rams and the seven lambs named in the wording. Assume each offering in his list is brought with exactly one of the two daily offerings. -/
namespace Talmud.AtonementDayOfferingsSplit
open Catalog

def words : List String := ["ועשה", "את", "אילו", "ואת", "איל", "העם", "ואת", "שבעת", "כבשים", "תמימים", "בני", "שנה", "דברי", "ר'", "אליעזר", "רבי", "עקיבא", "אומר", "עם", "תמיד", "של", "שחר", "היו", "קרבין", "ופר", "העולה", "ושעיר", "הנעשה", "בחוץ", "היו", "קרבין", "עם", "תמיד", "של", "בין", "הערבים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["עקיבא"]) else
  false

theorem textualCase (r l : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 12 = ["ועשה", "את", "אילו", "ואת", "איל", "העם", "ואת", "שבעת", "כבשים", "תמימים", "בני", "שנה"]) ∧
    (r = 2 → l = 7 → r + l = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m e t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 6 = ["עם", "תמיד", "של", "שחר", "היו", "קרבין"] ∧
     (words.drop 31).take 5 = ["עם", "תמיד", "של", "בין", "הערבים"]) ∧
    (m + e = t → e = t - m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AtonementDayOfferingsSplit
