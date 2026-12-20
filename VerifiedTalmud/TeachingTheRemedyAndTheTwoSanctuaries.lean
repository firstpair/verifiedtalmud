import VerifiedTalmud.Catalog
/-! 2a:5, 2a:14. Compare wording selected by legal origin with wording selected by number of details. In the two examples those features coincide. The readings separate precisely when they come apart. The application reported by Rav Yehuda from Shmuel prompts the question about the two terms. Keep the first direction, reject the proposed ark reference for the converse, and test the alternative from the construction command. -/
namespace Talmud.TeachingTheRemedyAndTheTwoSanctuaries
open Catalog

def paragraph5 : List String := ["ואיבעית", "אימא", "דאורייתא", "נמי", "תני", "תקנתא", "אלא", "סוכה", "דנפישין", "מיליה", "פסיק", "ותני", "פסולה", "מבוי", "דלא", "נפישי", "מיליה", "תני", "תקנתא"]
def paragraph14 : List String := ["בשלמא", "מקדש", "דאיקרי", "משכן", "דכתיב", "(ויקרא", "כו,", "ד)", "ונתתי", "(את)", "משכני", "בתוככם", "אלא", "משכן", "דאיקרי", "מקדש", "מנלן", "אילימא", "מדכתיב", "(במדבר", "י,", "כא)", "(ונשאו)", "הקהתים", "נושאי", "המקדש", "והקימו", "את", "המשכן", "עד", "בואם"]
def context2ap13 : List String := ["אשכחן", "משכן", "דאיקרי", "מקדש", "ומקדש", "דאיקרי", "משכן", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "שלמים", "ששחטן", "קודם", "פתיחת", "דלתות", "ההיכל", "פסולין", "שנאמר", "(ויקרא", "ג,", "ב)", "ושחטו", "פתח", "אהל", "מועד", "בזמן", "שפתוחין", "ולא", "בזמן", "שהן", "נעולים", "והא", "כי", "כתיב", "ההיא", "במשכן", "כתיב", "אלא", "אשכחן", "מקדש", "דאיקרי", "משכן", "ומשכן", "דאיקרי", "מקדש"]
def context2ap4 : List String := ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]
def context2bp1 : List String := ["ההוא", "בארון", "כתיב", "אלא", "מהכא", "(שמות", "כה,", "ח)", "ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"]
def words : List String := paragraph5 ++ paragraph14

def remedy (byCount biblical many : Bool) := if byCount then !many else !biblical
def exchange (first reverseFromArk other : Bool) := first && (reverseFromArk || other)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context2ap13.drop 12).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context2ap13.drop 15).take 2 = ["אמר", "שמואל"]) else
  false

theorem presentation (b m : Bool) :
    ((context2ap4.drop 0).take 4 = ["סוכה", "דאורייתא", "תני", "פסולה"] ∧
     (words.drop 2).take 4 = ["דאורייתא", "נמי", "תני", "תקנתא"] ∧
     (words.drop 7).take 3 = ["סוכה", "דנפישין", "מיליה"] ∧
     (words.drop 13).take 6 = ["מבוי", "דלא", "נפישי", "מיליה", "תני", "תקנתא"]) ∧
    (remedy true b m = remedy false b m ↔ b = m) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem names (alt : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context2bp1.drop 0).take 5 = ["ההוא", "בארון", "כתיב", "אלא", "מהכא"] ∧
     (context2bp1.drop 8).take 5 = ["ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"] ∧
     (words.drop 20).take 3 = ["מקדש", "דאיקרי", "משכן"] ∧
     (words.drop 32).take 4 = ["משכן", "דאיקרי", "מקדש", "מנלן"] ∧
     (words.drop 42).take 3 = ["הקהתים", "נושאי", "המקדש"]) ∧
    (exchange true false alt = alt ∧ exchange true false true = exchange true true false) := by
  refine ⟨by decide, ?_⟩
  cases alt <;> decide

end Talmud.TeachingTheRemedyAndTheTwoSanctuaries
