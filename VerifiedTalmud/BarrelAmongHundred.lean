import VerifiedTalmud.Catalog
/-! 74b:6–8. A barrel’s fall is noticed and a fig’s is not. Rabba limits the leniency to the barrel; Rav Yosef extends it to the fig. One barrel of teruma among a hundred others. -/
namespace Talmud.BarrelAmongHundred
open Catalog

def paragraph6 : List String := ["אמר", "רבה", "לא", "התיר", "ר\"ל", "אלא", "חבית", "דמינכרא", "נפילתה", "אבל", "תאינה", "לא", "ורב", "יוסף", "אמר", "אפילו", "תאינה", "כנפילתה", "כך", "עלייתה"]
def paragraph7 : List String := ["א\"ר", "אלעזר", "חבית", "של", "תרומה", "שנפלה", "בק'", "חביות", "פותח", "אחד", "מהן", "ונוטל", "הימנה", "כדי", "דימועה", "ושותה"]
def paragraph8 : List String := ["יתיב", "רב", "דימי", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "ר\"נ", "גמע", "ושתי", "קא", "חזינא", "הכא", "אלא", "אימא", "נפתחה", "אחת", "מהן", "נוטל", "הימנה", "כדי", "דימוע", "ושותה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev permitted (fallNoticeable followsYosef : Bool) := fallNoticeable || followsYosef
abbrev mixture (teruma ordinary : Nat) : Nat := teruma + ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "לא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 21).take 2 = ["אלעזר", "חבית"]) else
  if p = «rav-dimi» then decide ((words.drop 37).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 15).take 5 = ["אפילו", "תאינה", "כנפילתה", "כך", "עלייתה"]) ∧
    (permitted false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 22).take 4 = ["חבית", "של", "תרומה", "שנפלה"]) ∧
    (mixture 1 100 = 101) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelAmongHundred
