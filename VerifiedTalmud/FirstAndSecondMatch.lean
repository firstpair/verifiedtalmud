import VerifiedTalmud.Catalog
/-! 2a:8–9. The first flag marks a first match. The Gemara assigns Rav’s teaching to the first match and Reish Lakish’s to the second. -/
namespace Talmud.FirstAndSecondMatch
open Catalog

def paragraph8 : List String := ["א\"ר", "שמואל", "בר", "רב", "יצחק", "כי", "הוה", "פתח", "ריש", "לקיש", "בסוטה", "אמר", "הכי", "אין", "מזווגין", "לו", "לאדם", "אשה", "אלא", "לפי", "מעשיו", "שנא'", "(תהלים", "קכה,", "ג)", "כי", "לא", "ינוח", "שבט", "הרשע", "על", "גורל", "הצדיקים", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "וקשין", "לזווגן", "כקריעת", "ים", "סוף,", "שנאמר", "(תהלים", "סח,", "ז)", "אלהים", "מושיב", "יחידים", "ביתה", "מוציא", "אסירים", "בכושרות"]
def paragraph9 : List String := ["איני", "והא", "אמר", "רב", "יהודה", "אמר", "רב", "ארבעים", "יום", "קודם", "יצירת", "הולד", "בת", "קול", "יוצאת", "ואומרת", "בת", "פלוני", "לפלוני", "בית", "פלוני", "לפלוני", "שדה", "פלוני", "לפלוני", "לא", "קשיא", "הא", "בזוג", "ראשון", "הא", "בזוג", "שני"]

def words : List String := paragraph8 ++ paragraph9
abbrev matched (firstMatch deedsFit : Bool) := firstMatch || deedsFit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 1).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 34).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 1 = ["יוחנן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 60).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 62).take 3 = ["אמר", "רב", "ארבעים"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 8 = ["אין", "מזווגין", "לו", "לאדם", "אשה", "אלא", "לפי", "מעשיו"]) ∧
    (matched false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 84).take 6 = ["הא", "בזוג", "ראשון", "הא", "בזוג", "שני"]) ∧
    (matched true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FirstAndSecondMatch
