import VerifiedTalmud.Catalog
/-! 20a:6. Rabbi Yehuda appeals to the king’s conduct and the reply invokes appeasement. With either general permission or a special public purpose sufficient, seeing the conduct forces the general conclusion only when the special ground is excluded. The observed action is identical in a model with permission alone and one with a special reason alone. No classifier of the action by itself can recover the general ruling. -/
namespace Talmud.DavidAndTheFuneralOfAbner
open Catalog

def words : List String := ["מתני׳", "מת", "לו", "מת", "אינו", "יוצא", "מפתח", "פלטרין", "שלו", "רבי", "יהודה", "אומר", "אם", "רוצה", "לצאת", "אחר", "המיטה", "יוצא", "שכן", "מצינו", "בדוד", "שיצא", "אחר", "מיטתו", "של", "אבנר", "שנאמר", "(שמואל", "ב", "ג,", "לא)", "והמלך", "דוד", "הולך", "אחר", "המיטה", "א\"ל", "לא", "היה", "הדבר", "אלא", "לפייס", "את", "העם", "וכשמברין", "אותו", "כל", "העם", "מסובין", "על", "הארץ", "והוא", "מיסב", "על", "הדרגש:"]

def explains (general special : Bool) := general || special

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["רבי", "יהודה"]) else
  if p = «king-david» then decide ((words.drop 32).take 1 = ["דוד"]) else
  if p = «abner» then decide ((words.drop 25).take 1 = ["אבנר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «king-david» = true ∧
     inPassage «abner» = true ∧
     (words.drop 12).take 6 = ["אם", "רוצה", "לצאת", "אחר", "המיטה", "יוצא"] ∧
     (words.drop 31).take 5 = ["והמלך", "דוד", "הולך", "אחר", "המיטה"] ∧
     (words.drop 37).take 7 = ["לא", "היה", "הדבר", "אלא", "לפייס", "את", "העם"]) ∧
    (((∀ general, explains general s = true → general = true) ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «king-david» = true ∧
     inPassage «abner» = true ∧
     (words.drop 18).take 8 = ["שכן", "מצינו", "בדוד", "שיצא", "אחר", "מיטתו", "של", "אבנר"] ∧
     (words.drop 41).take 3 = ["לפייס", "את", "העם"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a b, f (explains a b) = a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true false).symm.trans (h false true); contradiction

end Talmud.DavidAndTheFuneralOfAbner
