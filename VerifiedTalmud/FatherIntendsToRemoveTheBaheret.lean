import VerifiedTalmud.Catalog
/-! 133a:7. The first flag marks an adult who intends the cutting, the second a father who intends it for his son. A minor has no intention of his own. The father intends to cut away his son’s leprous mark, so the intention exists. -/
namespace Talmud.FatherIntendsToRemoveTheBaheret
open Catalog

def words : List String := ["תינח", "גדול", "קטן", "מאי", "איכא", "למימר", "אמר", "רב", "משרשיא", "באומר", "אבי", "הבן", "לקוץ", "בהרת", "דבנו", "הוא", "קא", "מתכוין"]

abbrev intends (adult fatherIntends : Bool) : Bool := adult || fatherIntends

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 7).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 6 = ["תינח", "גדול", "קטן", "מאי", "איכא", "למימר"]) ∧
    (intends true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 9).take 9 = ["באומר", "אבי", "הבן", "לקוץ", "בהרת", "דבנו", "הוא", "קא", "מתכוין"]) ∧
    (intends false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FatherIntendsToRemoveTheBaheret
