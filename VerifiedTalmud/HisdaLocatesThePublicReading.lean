import VerifiedTalmud.Catalog
/-! 41a:1. The square is described in relation to the Water Gate. The first location records the biblical landmark. Rav Ḥisda identifies the women’s courtyard as the setting of the reading. This gloss follows the quoted verse. -/
namespace Talmud.HisdaLocatesThePublicReading
open Catalog

def words : List String := ["(נחמיה", "ח,", "ג)", "ויקרא", "בו", "לפני", "הרחוב", "אשר", "לפני", "שער", "המים", "אמר", "רב", "חסדא", "בעזרת", "נשים"]

abbrev locations := ["Water Gate","women’s courtyard"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 8 = ["ויקרא", "בו", "לפני", "הרחוב", "אשר", "לפני", "שער", "המים"]) ∧
    (locations.head? = some "Water Gate" ∧ (words.drop 9).take 2 = ["שער","המים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 5 = ["אמר", "רב", "חסדא", "בעזרת", "נשים"]) ∧
    (locations.getLast? = some "women’s courtyard" ∧ (words.reverse.take 2).reverse = ["בעזרת","נשים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaLocatesThePublicReading
