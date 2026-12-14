import VerifiedTalmud.Catalog
/-! 116a:9. Take one dipping on other nights and two on this night. Rava counts required dippings. None is required on other nights and two on this night. -/
namespace Talmud.DippingCountsRevised
open Catalog

def words : List String := ["מה", "נשתנה", "הלילה", "הזה", "מכל", "הלילות", "שבכל", "הלילות", "אנו", "מטבילין", "פעם", "אחת", "הלילה", "הזה", "שתי", "פעמים:", "מתקיף", "לה", "רבא", "אטו", "כל", "יומא", "לא", "סגיא", "דלא", "מטבלא", "חדא", "זימנא", "אלא", "אמר", "רבא", "הכי", "קתני", "שבכל", "הלילות", "אין", "אנו", "חייבין", "לטבל", "אפילו", "פעם", "אחת", "הלילה", "הזה", "שתי", "פעמים"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["אנו", "מטבילין", "פעם", "אחת"]) ∧
    (a = 1 → b = 2 → b - a = 1 ∧ b = 2*a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 35).take 7 = ["אין", "אנו", "חייבין", "לטבל", "אפילו", "פעם", "אחת"]) ∧
    (r = 0 → n = 2 → n - r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DippingCountsRevised
