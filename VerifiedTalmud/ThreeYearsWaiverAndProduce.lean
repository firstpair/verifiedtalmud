import VerifiedTalmud.Catalog
/-! 29a:2–3. A person waives his rights for one year and for two, but not for three. If the first two years were waived, the produce returned would exclude them; but Rav Naḥman says the land and all its produce return, so the reason fails whenever produce was eaten for at least one year. -/
namespace Talmud.ThreeYearsWaiverAndProduce
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "רבא", "שתא", "קמייתא", "מחיל", "איניש", "תרתי", "מחיל", "תלת", "לא", "מחיל"]
def paragraph3 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "כי", "הדרא", "ארעא", "תיהדר", "לבר", "מפירי", "אלמה", "אמר", "רב", "נחמן", "הדרא", "ארעא", "והדרי", "פירי"]

def words : List String := paragraph2 ++ paragraph3
abbrev waived (years : Nat) : Bool := decide (years < 3)
abbrev owedUnderWaiver (years : Nat) : Nat := years - 2
abbrev owedNahman (years : Nat) : Nat := years

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "שתא"]) else
  if p = «abaye» then decide ((words.drop 12).take 4 = ["אמר", "ליה", "אביי", "אלא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 24).take 4 = ["אמר", "רב", "נחמן", "הדרא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 5 = ["תרתי", "מחיל", "תלת", "לא", "מחיל"]) ∧
    (waived 2 = true ∧ waived 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 4 = ["הדרא", "ארעא", "והדרי", "פירי"]) ∧
    (1 ≤ y → owedUnderWaiver y < owedNahman y) := by
  refine ⟨by decide, ?_⟩
  unfold owedUnderWaiver owedNahman
  omega

end Talmud.ThreeYearsWaiverAndProduce
