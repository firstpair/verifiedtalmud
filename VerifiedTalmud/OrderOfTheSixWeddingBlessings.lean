import VerifiedTalmud.Catalog
/-! 8a:1–6. The general blessing opens the first three. The short second formula and the longer third close with the same noun. Zion and her children precede the couple. The last formula shifts from groom and bride to groom with the bride. -/
namespace Talmud.OrderOfTheSixWeddingBlessings
open Catalog

def paragraph1 : List String := ["שהכל", "ברא", "לכבודו"]
def paragraph2 : List String := ["ויוצר", "האדם"]
def paragraph3 : List String := ["ואשר", "יצר", "את", "האדם", "בצלמו", "בצלם", "דמות", "תבניתו", "והתקין", "לו", "ממנו", "בנין", "עדי", "עד", "ברוך", "אתה", "ה'", "יוצר", "האדם"]
def paragraph4 : List String := ["שוש", "תשיש", "ותגל", "העקרה", "בקבוץ", "בניה", "לתוכה", "בשמחה", "ברוך", "אתה", "ה'", "משמח", "ציון", "בבניה"]
def paragraph5 : List String := ["שמח", "תשמח", "ריעים", "האהובים", "כשמחך", "יצירך", "בגן", "עדן", "מקדם", "ברוך", "אתה", "ה'", "משמח", "חתן", "וכלה"]
def paragraph6 : List String := ["ברוך", "אתה", "ה'", "אמ\"ה", "אשר", "ברא", "ששון", "ושמחה", "חתן", "וכלה", "גילה", "רינה", "דיצה", "חדוה", "אהבה", "ואחוה", "ושלום", "וריעות", "מהרה", "ה'", "אלהינו", "ישמע", "בערי", "יהודה", "ובחוצות", "ירושלים", "קול", "ששון", "וקול", "שמחה", "קול", "חתן", "וקול", "כלה", "קול", "מצהלות", "חתנים", "מחופתם", "ונערים", "ממשתה", "נגינתם", "בא\"י", "משמח", "חתן", "עם", "הכלה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev endings138 (p : List String) (n : Nat) := p.drop (p.length - n)
abbrev creation138 := [paragraph1,paragraph2,paragraph3]
abbrev joys138 := [paragraph4,paragraph5,paragraph6]

theorem textualCase  :
    ((words.drop 0).take 3 = ["שהכל", "ברא", "לכבודו"] ∧
     (words.drop 3).take 2 = ["ויוצר", "האדם"] ∧
     (words.drop 22).take 2 = ["יוצר", "האדם"]) ∧
    (creation138.length = 3 ∧ endings138 paragraph2 1 = ["האדם"] ∧ endings138 paragraph3 1 = endings138 paragraph2 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 3 = ["משמח", "ציון", "בבניה"] ∧
     (words.drop 50).take 3 = ["משמח", "חתן", "וכלה"] ∧
     (words.drop 95).take 4 = ["משמח", "חתן", "עם", "הכלה"]) ∧
    (joys138.length = 3 ∧ endings138 paragraph4 3 = ["משמח","ציון","בבניה"] ∧ endings138 paragraph5 3 = ["משמח","חתן","וכלה"] ∧ endings138 paragraph6 4 = ["משמח","חתן","עם","הכלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrderOfTheSixWeddingBlessings
