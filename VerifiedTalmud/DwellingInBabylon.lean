import VerifiedTalmud.Catalog
/-! 111a:15. The first flag marks residence in Babylon, the second in the Land of Israel; the verse calls Zion “dwelling with the daughter of Babylon.” Babylon will not see the birth pangs of the Messiah, which Abaye applied to Hutzal of Benjamin; the second flag marks that era. -/
namespace Talmud.DwellingInBabylon
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "כל", "הדר", "בבבל", "כאילו", "דר", "בארץ", "ישראל", "שנאמר", "(זכריה", "ב,", "יא)", "הוי", "ציון", "המלטי", "יושבת", "בת", "בבל", "אמר", "אביי", "נקטינן", "בבל", "לא", "חזיא", "חבלי", "דמשיח", "תרגמה", "אהוצל", "דבנימין", "וקרו", "ליה", "קרנא", "דשיזבתא"]

abbrev likeEretzYisrael (inBabylon inLand : Bool) := inLand || inBabylon
abbrev seesBirthPangs (inBabylon messianicEra : Bool) := messianicEra && !inBabylon

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["כל", "הדר", "בבבל", "כאילו", "דר", "בארץ", "ישראל"]) ∧
    (likeEretzYisrael true false = true ∧ likeEretzYisrael false false = false ∧ likeEretzYisrael b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 6 = ["נקטינן", "בבל", "לא", "חזיא", "חבלי", "דמשיח"]) ∧
    (seesBirthPangs true true = false ∧ seesBirthPangs false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DwellingInBabylon
