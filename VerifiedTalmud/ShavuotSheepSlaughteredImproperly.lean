import VerifiedTalmud.Catalog
/-! 48b:3. The flag says whether the Shavuot sheep were slaughtered as commanded. They are left until their form decays and then burned. -/
namespace Talmud.ShavuotSheepSlaughteredImproperly
open Catalog

def words : List String := ["כי", "אתא", "רב", "יצחק", "תני", "כבשי", "עצרת", "ששחטן", "שלא", "כמצותן", "פסולין", "ותעובר", "צורתן", "ויצאו", "לבית", "השריפה"]

abbrev fit2430 (properly : Bool) : Bool := properly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 4 = ["כי", "אתא", "רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 6 = ["כבשי", "עצרת", "ששחטן", "שלא", "כמצותן", "פסולין"]) ∧
    (fit2430 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 11).take 5 = ["ותעובר", "צורתן", "ויצאו", "לבית", "השריפה"]) ∧
    (fit2430 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavuotSheepSlaughteredImproperly
