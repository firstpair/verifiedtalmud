import VerifiedTalmud.Catalog
/-! 10a:4–6. The flags mark Rabbi Eliezer’s view and rain drawn from the ocean. Rav Yitzḥak bar Yosef, citing Rabbi Yoḥanan, reads the two spellings חשכת and חשרת. Rabbi Eliezer is not named in these paragraphs; the English supplies him. He follows Rav Dimi’s report from the West: bright clouds hold little water, dark clouds much. The factor two is only an illustration of “more”. -/
namespace Talmud.SweetenedInTheClouds
open Catalog

def paragraph4 : List String := ["אמר", "מר", "ממתקין", "הן", "בעבים", "מנליה", "דא\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "כתיב", "(תהלים", "יח,", "יב)", "חשכת", "מים", "עבי", "שחקים", "וכתיב", "(שמואל", "ב", "כב,", "יב)", "חשרת", "מים", "עבי", "שחקים"]
def paragraph5 : List String := ["שקול", "כף", "ושדי", "אריש", "וקרי", "ביה", "חכשרת"]
def paragraph6 : List String := ["ור'", "יהושע", "בהני", "קראי", "מאי", "דריש", "בהו", "סבר", "לה", "כי", "הא", "דכי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "נהור", "ענני", "זעירין", "מוהי", "חשוך", "ענני", "סגיין", "מוהי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev sweetInClouds (eliezerView fromOcean : Bool) := eliezerView && fromOcean
abbrev waterAmount (dark : Bool) (base : Nat) : Nat := if dark then 2 * base else base

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 7).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["יוחנן", "כתיב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 36).take 2 = ["ור'", "יהושע"]) else
  if p = «rav-dimi» then decide ((words.drop 49).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 16).take 4 = ["חשכת", "מים", "עבי", "שחקים"]) ∧
    (sweetInClouds true true = true ∧ sweetInClouds false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 54).take 8 = ["נהור", "ענני", "זעירין", "מוהי", "חשוך", "ענני", "סגיין", "מוהי"]) ∧
    (waterAmount false 1 < waterAmount true 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SweetenedInTheClouds
