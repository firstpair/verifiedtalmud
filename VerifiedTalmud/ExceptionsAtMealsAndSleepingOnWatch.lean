import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:17, 27b:18. Continue the instructions of Rav and Rav Huna to their respective sons. In the case of needing to spit, model the two exceptions given for food, without treating this account as medical guidance. Read failure to answer the greeting as the second sign as in the aligned explanation. Permission to burn a garment in the account is distinguished from its actual use in the case recalled by Eliezer ben Yaakov. -/
namespace Talmud.ExceptionsAtMealsAndSleepingOnWatch
open Catalog

def paragraph17 : List String := ["כל", "מילי", "לא", "תיפלוט", "באפי", "רבך", "בר", "מקרא", "ודייסא", "דכפתילה", "של", "אבר", "דמו"]
def paragraph18 : List String := ["תנן", "התם", "איש", "הר", "הבית", "היה", "מחזר", "על", "כל", "משמר", "ומשמר", "ואבוקות", "דולקות", "לפניו", "וכל", "משמר", "שאינו", "עומד", "וא\"ל", "איש", "הר", "הבית"]
def context27bp14 : List String := ["א\"ל", "רב", "לחייא", "בריה", "וכן", "א\"ל", "רב", "הונא", "לרבה", "בריה", "חשיך", "תקין", "נפשך", "וקדים", "תקין", "נפשך", "כי", "היכי", "דלא", "תרחק", "תוב", "וגלי", "כסי", "וקום"]
def context28ap1 : List String := ["שלום", "עליך", "ניכר", "שהוא", "ישן", "חובטו", "במקלו", "ורשות", "היתה", "לו", "לשרוף", "את", "כסותו", "והם", "אומרים", "מה", "קול", "בעזרה", "קול", "בן", "לוי", "לוקה", "ובגדיו", "נשרפין", "שישן", "לו", "על", "משמר", "ר'", "אליעזר", "בן", "יעקב", "אומר", "פעם", "אחת", "מצאו", "את", "אחי", "אמי", "ישן", "ושרפו", "את", "כסותו"]
def words : List String := paragraph17 ++ paragraph18

def restrain (teacher gourd porridge : Bool) := teacher && !(gourd || porridge)
def sleeping (stands answers : Bool) := !stands && !answers

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context27bp14.drop 1).take 1 = ["רב"]) else
  if p = «rav-hiyya-b-rav» then decide ((context27bp14.drop 2).take 2 = ["לחייא", "בריה"]) else
  if p = «rav-huna» then decide ((context27bp14.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((context27bp14.drop 8).take 2 = ["לרבה", "בריה"]) else
  if p = «eliezer-ben-yaakov-middot» then decide ((context28ap1.drop 28).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem pairedAdvice (g p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 2).take 7 = ["לא", "תיפלוט", "באפי", "רבך", "בר", "מקרא", "ודייסא"]) ∧
    (restrain true g p ≠ restrain false g p ↔ g = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

theorem theWatchInspector (s a : Bool) :
    (inPassage «eliezer-ben-yaakov-middot» = true ∧
     (context28ap1.drop 0).take 5 = ["שלום", "עליך", "ניכר", "שהוא", "ישן"] ∧
     (context28ap1.drop 7).take 6 = ["ורשות", "היתה", "לו", "לשרוף", "את", "כסותו"] ∧
     (words.drop 27).take 4 = ["וכל", "משמר", "שאינו", "עומד"]) ∧
    (sleeping s a ≠ (!s) ↔ s = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.ExceptionsAtMealsAndSleepingOnWatch
