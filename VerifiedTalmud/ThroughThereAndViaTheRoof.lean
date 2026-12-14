import VerifiedTalmud.Catalog
/-! 10b:15. Door, “through there,” and ladder, “via the roof.” Rav Pappa expounds bed, “upon which one is fruitful and multiplies.” Rav Naḥman bar Yitzḥak’s statement begins at the end of the paragraph and continues in the next. -/
namespace Talmud.ThroughThereAndViaTheRoof
open Catalog

def words : List String := ["דשא", "אמר", "רבא", "דרך", "שם", "דרגא", "אמר", "רבא", "דרך", "גג", "פוריא", "א\"ר", "פפא", "שפרין", "ורבין", "עליה", "אמר", "רב", "נחמן", "בר", "יצחק"]

abbrev explained (rava pappa : Nat) : Nat := rava + pappa

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["דשא", "אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 12).take 2 = ["פפא", "שפרין"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 16).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 10 = ["דשא", "אמר", "רבא", "דרך", "שם", "דרגא", "אמר", "רבא", "דרך", "גג"]) ∧
    (explained 2 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 4 = ["פפא", "שפרין", "ורבין", "עליה"]) ∧
    (explained 2 1 = 3 ∧ explained 0 1 < explained 2 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThroughThereAndViaTheRoof
