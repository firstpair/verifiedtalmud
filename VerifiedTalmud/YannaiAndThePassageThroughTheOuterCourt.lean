import VerifiedTalmud.Catalog
/-! 75a:9. In Rav Dimi’s report of Rabbi Yannai, neither rule turns on permission in the inner court. Taking the strict reading to include both local statuses, the two views diverge exactly when passage through the outer court is at issue. Even observing the answers of both authorities cannot reconstruct the permission status of the inner courtyard when passage is fixed. -/
namespace Talmud.YannaiAndThePassageThroughTheOuterCourt
open Catalog

def words : List String := ["גמ׳", "כי", "אתא", "רב", "דימי", "א\"ר", "ינאי", "זו", "דברי", "רבי", "עקיבא", "דאמר", "אפילו", "רגל", "המותרת", "במקומה", "אוסרת", "שלא", "במקומה", "אבל", "חכמים", "אומרים", "כשם", "שרגל", "המותרת", "אינה", "אוסרת", "כך", "רגל", "האסורה", "אינה", "אוסרת"]

def strict (passes localAllowed : Bool) := (passes && localAllowed) || (passes && !localAllowed)
def lenient (_passes : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 6).take 1 = ["ינאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 7 = ["אפילו", "רגל", "המותרת", "במקומה", "אוסרת", "שלא", "במקומה"] ∧
     (words.drop 27).take 5 = ["כך", "רגל", "האסורה", "אינה", "אוסרת"]) ∧
    (strict p l ≠ lenient p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 4 = ["זו", "דברי", "רבי", "עקיבא"] ∧
     (words.drop 22).take 5 = ["כשם", "שרגל", "המותרת", "אינה", "אוסרת"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ l, f (strict true l) (lenient true) = l) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true).symm.trans (h false); contradiction

end Talmud.YannaiAndThePassageThroughTheOuterCourt
