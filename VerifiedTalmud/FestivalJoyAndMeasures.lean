import VerifiedTalmud.Catalog
/-! 109a:4–6. A true flag marks a man, who rejoices with wine in Rabbi Yehuda’s teaching. Women receive garments as Rav Yosef describes. Let s be the Sepphoris measure and q a quarter of it. Rabbi Yoḥanan says the older Tiberian measure exceeded it by a quarter. -/
namespace Talmud.FestivalJoyAndMeasures
open Catalog

def paragraph4 : List String := ["רבי", "יהודה", "אומר", "אנשים", "בראוי", "להם", "ונשים", "בראוי", "להן", "אנשים", "בראוי", "להם", "ביין", "ונשים", "במאי", "תני", "רב", "יוסף", "בבבל", "בבגדי", "צבעונין", "בארץ", "ישראל", "בבגדי", "פשתן", "מגוהצין"]
def paragraph5 : List String := ["תניא", "רבי", "יהודה", "בן", "בתירא", "אומר", "בזמן", "שבית", "המקדש", "קיים", "אין", "שמחה", "אלא", "בבשר", "שנאמר", "(דברים", "כז,", "ז)", "וזבחת", "שלמים", "ואכלת", "שם", "ושמחת", "לפני", "ה'", "אלהיך", "ועכשיו", "שאין", "בית", "המקדש", "קיים", "אין", "שמחה", "אלא", "ביין", "שנאמר", "(תהלים", "קד,", "טו)", "ויין", "ישמח", "לבב", "אנוש"]
def paragraph6 : List String := ["אמר", "רבי", "יצחק", "קסתא", "דמוריסא", "דהוה", "בציפורי", "היא", "הות", "כמין", "לוגא", "דמקדשא", "ובה", "משערין", "רביעית", "של", "פסח", "אמר", "רבי", "יוחנן", "תמנייתא", "קדמייתא", "דהוה", "בטבריא", "הות", "יתירה", "על", "דא", "ריבעא", "ובה", "משערין", "רביעית", "של", "פסח"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev withWine (man : Bool) := man

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 1 = ["יוסף"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 71).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 88).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["אנשים", "בראוי", "להם", "ביין"]) ∧
    (withWine a = withWine b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t s q : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 93).take 5 = ["הות", "יתירה", "על", "דא", "ריבעא"]) ∧
    (t = s + q → 4*q = s → 4*t = 5*s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FestivalJoyAndMeasures
