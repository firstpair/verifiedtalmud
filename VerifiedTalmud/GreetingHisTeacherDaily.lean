import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:19–20. The flag marks that he did it daily. He went every day to greet his teacher. The flags mark that one sees the wise in their death and in their life. If seeing them in death brings life, seeing them in life does so all the more: either suffices. -/
namespace Talmud.GreetingHisTeacherDaily
open Catalog

def paragraph19 : List String := ["אמרו", "ליה", "ממאן", "שמיעא", "לך", "מפרקיה", "דרבי", "יעקב", "שמיע", "לי", "דרבי", "יעקב", "איש", "כפר", "חיטייא", "הוה", "מקביל", "אפיה", "דרביה", "כל", "יומא", "כי", "קש", "א\"ל", "לא", "נצטער", "מר", "דלא", "יכיל", "מר"]
def paragraph20 : List String := ["אמר", "ליה", "מי", "זוטר", "מאי", "דכתיב", "בהו", "ברבנן", "(תהלים", "מט,", "י)", "ויחי", "עוד", "לנצח", "לא", "יראה", "השחת", "כי", "יראה", "חכמים", "ימותו", "ומה", "הרואה", "חכמים", "במיתתן", "יחיה", "בחייהן", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph19 ++ paragraph20
abbrev greets (p : Person) (daily : Bool) : Bool := decide (p = «rabbi-yaakov-of-kfar-hitiyya») && daily
abbrev livesLonger (seesInDeath seesInLife : Bool) : Bool := seesInDeath || seesInLife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-of-kfar-hitiyya» then decide ((words.drop 11).take 4 = ["יעקב", "איש", "כפר", "חיטייא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yaakov-of-kfar-hitiyya» = true ∧
     (words.drop 10).take 11 = ["דרבי", "יעקב", "איש", "כפר", "חיטייא", "הוה", "מקביל", "אפיה", "דרביה", "כל", "יומא"]) ∧
    (greets «rabbi-yaakov-of-kfar-hitiyya» d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rabbi-yaakov-of-kfar-hitiyya» = true ∧
     (words.drop 51).take 10 = ["ומה", "הרואה", "חכמים", "במיתתן", "יחיה", "בחייהן", "על", "אחת", "כמה", "וכמה"]) ∧
    (livesLonger d l = true ↔ d = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.GreetingHisTeacherDaily
