import VerifiedTalmud.Catalog
/-! 88a:4. Encode two alternative grounds for inclusion in this argument about conspiring witnesses. Hold other requirements fixed. Assume the independent ground invoked by Rav Sheshet applies to this case. -/
namespace Talmud.BrotherhoodAndRemoval
open Catalog

def words : List String := ["אלא", "מעתה", "לר'", "יהודה", "זוממי", "עבד", "לא", "יהרוגו", "דכתיב", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו", "אמר", "רבא", "אמר", "רב", "ששת", "אמר", "קרא", "(דברים", "יט,", "יט)", "ובערת", "הרע", "מקרבך", "מכל", "מקום"]

abbrev included (brother independent : Bool) := brother || independent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 22).take 1 = ["ששת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 6 = ["ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו"] ∧
     (words.drop 28).take 5 = ["ובערת", "הרע", "מקרבך", "מכל", "מקום"]) ∧
    (included a b ≠ a ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 5 = ["אמר", "רבא", "אמר", "רב", "ששת"]) ∧
    (included b true = included (!b) true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrotherhoodAndRemoval
