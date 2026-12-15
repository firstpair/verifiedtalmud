import VerifiedTalmud.Catalog
/-! 17a:4. The first flag marks Rabbi Meir’s view, the second a ewe born of a goat or a goat of a ewe. Rabbi Meir obligates such a birth in the firstborn laws. Rav Oshaya is the Babylonian Rav Hoshaya. The Rabbis exempt a mixed birth; an ordinary birth is obligated on every view. -/
namespace Talmud.EweBornOfAGoat
open Catalog

def words : List String := ["רחל", "שילדה", "מין", "עז", "כו':", "אתא", "רב", "אושעיא", "מנהרדעא", "ואייתי", "מתניתא", "בידיה", "רחל", "בת", "עז", "ועז", "בת", "רחל", "ר'", "מאיר", "מחייב", "וחכמים", "פוטרין"]

abbrev obligated (meirView mixedBirth : Bool) : Bool := !mixedBirth || meirView

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 6).take 2 = ["רב", "אושעיא"]) else
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["רחל", "בת", "עז", "ועז", "בת", "רחל"]) ∧
    (obligated true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 2 = ["וחכמים", "פוטרין"]) ∧
    (obligated false true = false ∧ obligated false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EweBornOfAGoat
