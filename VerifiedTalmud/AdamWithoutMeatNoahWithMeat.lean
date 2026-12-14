import VerifiedTalmud.Catalog
/-! 59b:13–14. The first flag marks the descendants of Noah, the second a limb taken from a living animal. Adam was given only plants, “to you it shall be for food”, so no meat was permitted to him. “As the green herb have I given you all” permits them meat, while “flesh with its life, its blood, you shall not eat” keeps the limb of a living animal forbidden. -/
namespace Talmud.AdamWithoutMeatNoahWithMeat
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "אדם", "הראשון", "לא", "הותר", "לו", "בשר", "לאכילה", "דכתיב", "(בראשית", "א,", "כט)", "לכם", "יהיה", "לאכלה", "ולכל", "חית", "הארץ", "ולא", "חית", "הארץ", "לכם"]
def paragraph14 : List String := ["וכשבאו", "בני", "נח", "התיר", "להם", "שנאמר", "(בראשית", "ט,", "ג)", "כירק", "עשב", "נתתי", "לכם", "את", "כל", "יכול", "לא", "יהא", "אבר", "מן", "החי", "נוהג", "בו", "ת\"ל", "(בראשית", "ט,", "ד)", "אך", "בשר", "בנפשו", "דמו", "לא", "תאכלו", "יכול", "אף", "לשרצים", "ת\"ל", "אך"]

def words : List String := paragraph13 ++ paragraph14
abbrev meatPermitted (noahide limbFromLiving : Bool) := noahide && !limbFromLiving

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "אדם"]) else
  if p = «adam» then decide ((words.drop 5).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «adam» = true ∧
     (words.drop 5).take 7 = ["אדם", "הראשון", "לא", "הותר", "לו", "בשר", "לאכילה"]) ∧
    (meatPermitted false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «adam» = true ∧
     (words.drop 26).take 5 = ["וכשבאו", "בני", "נח", "התיר", "להם"]) ∧
    (meatPermitted true false = true ∧ meatPermitted n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AdamWithoutMeatNoahWithMeat
