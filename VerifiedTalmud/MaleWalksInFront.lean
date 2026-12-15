import VerifiedTalmud.Catalog
/-! 18b:2–4. The first flag says the one in front is a woman, the second that she is his wife. Rav Naḥman bar Yitzḥak reasons that the male walked first, since one may not walk behind a woman, even his own wife. The flag says he does it to look at her, the number measures his other merits. Even one like Moses our teacher does not escape judgment; merit does not change the outcome. -/
namespace Talmud.MaleWalksInFront
open Catalog

def paragraph2 : List String := ["ויביאה", "אל", "האדם", "מלמד", "שעשה", "הקב\"ה", "שושבינות", "לאדם", "הראשון", "מכאן", "לגדול", "שיעשה", "שושבינות", "לקטן", "ואל", "ירע", "לו"]
def paragraph3 : List String := ["ולמאן", "דאמר", "פרצוף", "הי", "מינייהו", "סגי", "ברישא", "אמר", "רב", "נחמן", "בר", "יצחק", "מסתברא", "דזכר", "סגי", "ברישא", "דתניא", "לא", "יהלך", "אדם", "אחורי", "אשה", "בדרך", "ואפי'", "היא", "אשתו", "נזדמנה", "על", "הגשר", "יסלקנה", "לצדדין", "וכל", "העובר", "אחורי", "אשה", "בנהר", "אין", "לו", "חלק", "לעולם", "הבא:"]
def paragraph4 : List String := ["תנו", "רבנן", "המרצה", "מעות", "לאשה", "מידו", "לידה", "או", "מידה", "לידו", "בשביל", "שיסתכל", "בה", "אפילו", "דומה", "למשה", "רבינו", "שקיבל", "תורה", "מהר", "סיני", "לא", "ינקה", "מדינה", "של", "גיהנם", "ועליו", "הכתוב", "אומר", "(משלי", "יא,", "כא)", "יד", "ליד", "לא", "ינקה", "רע", "לא", "ינקה", "מדינה", "של", "גיהנם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev permittedBehind (woman wife : Bool) : Bool := !woman && !(woman && wife)
abbrev punished (toLook : Bool) (merit : Nat) : Bool := toLook && merit ≥ 0

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 7).take 1 = ["לאדם"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 25).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «moses» then decide ((words.drop 73).take 1 = ["למשה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «adam» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «moses» = true ∧
     (words.drop 29).take 4 = ["מסתברא", "דזכר", "סגי", "ברישא"]) ∧
    (permittedBehind true w = false ∧ permittedBehind false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «adam» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «moses» = true ∧
     (words.drop 60).take 5 = ["המרצה", "מעות", "לאשה", "מידו", "לידה"]) ∧
    (punished true 100 = true ∧ punished true 0 = true ∧ punished false 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaleWalksInFront
