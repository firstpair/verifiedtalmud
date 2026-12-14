import VerifiedTalmud.Catalog
/-! 10a:20–21. A true flag marks the closing verses. Rabba bar Rav Sheila, who gives the answer, has no catalog entry. A true flag marks the divine maker. The human artist draws a form and cannot animate it. Mar Ukva appears as an alternative for the one who arranged the teachings. -/
namespace Talmud.ArtistWithoutBreath
open Catalog

def paragraph20 : List String := ["מאי", "משמע", "דעל", "יום", "המיתה", "נאמר", "אמר", "רבה", "בר", "רב", "שילא", "מסיפא", "דעניינא", "דכתיב", "(תהלים", "קד,", "כט)", "תסתיר", "פניך", "יבהלון", "תוסף", "רוחם", "יגועון", "וגו'"]
def paragraph21 : List String := ["רב", "שימי", "בר", "עוקבא", "ואמרי", "לה", "מר", "עוקבא", "הוה", "שכיח", "קמיה", "דר'", "שמעון", "בן", "פזי", "והוה", "מסדר", "אגדתא", "קמיה", "דר'", "יהושע", "בן", "לוי", "אמר", "ליה", "מאי", "דכתיב", "(תהלים", "קג,", "א)", "ברכי", "נפשי", "את", "ה'", "וכל", "קרבי", "את", "שם", "קדשו", "אמר", "ליה", "בא", "וראה", "שלא", "כמדת", "הקדוש", "ברוך", "הוא", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "צר", "צורה", "על", "גבי", "הכותל", "ואינו", "יכול", "להטיל", "בה", "רוח", "ונשמה", "קרבים", "ובני", "מעים", "והקב\"ה", "אינו", "כן", "צר", "צורה", "בתוך", "צורה", "ומטיל", "בה", "רוח", "ונשמה", "קרבים", "ובני", "מעים", "והיינו", "דאמרה", "חנה", "(שמואל", "א", "ב,", "ב)", "אין", "קדוש", "כה'", "כי", "אין", "בלתך", "ואין", "צור", "כאלהינו."]

def words : List String := paragraph20 ++ paragraph21
abbrev proves (closing : Bool) := closing
abbrev canAnimate (divine : Bool) := divine

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 30).take 2 = ["מר", "עוקבא"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 36).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 44).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 6 = ["מאי", "משמע", "דעל", "יום", "המיתה", "נאמר"] ∧
     (words.drop 11).take 3 = ["מסיפא", "דעניינא", "דכתיב"]) ∧
    (proves e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 78).take 11 = ["צר", "צורה", "על", "גבי", "הכותל", "ואינו", "יכול", "להטיל", "בה", "רוח", "ונשמה"]) ∧
    (canAnimate m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ArtistWithoutBreath
