import VerifiedTalmud.Catalog
/-! 3a:8–10. The flags mark that a day of the month would be written explicitly and that “the second” for a weekday is not found in Scripture. ר"א is read as Rabbi Elazar, the Amora, following the English and his dispute with Rabbi Yoḥanan here. Ravina’s objection is left unnamed, since the catalog cannot tell which Ravina he is. The flags are as before. The weekday reading fails because Scripture never writes “the second” of the week, and the two “seconds” are compared, both months. -/
namespace Talmud.SecondMonthOfTheReign
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "ר\"א", "מהכא", "(ב", "דברי", "הימים", "ג,", "ב)", "ויחל", "לבנות", "בחדש", "השני", "בשני", "בשנת", "ארבע", "למלכותו", "מאי", "שני", "לאו", "שני", "לירח", "שמונין", "בו", "למלכותו"]
def paragraph9 : List String := ["מתקיף", "לה", "רבינא", "ואימא", "שני", "בחדש", "א\"כ", "שני", "בחדש", "בהדיה", "הוה", "כתיב", "ביה"]
def paragraph10 : List String := ["ואימא", "בשני", "בשבת", "חדא", "דלא", "אשכחן", "שני", "בשבת", "דכתיב", "ועוד", "מקיש", "שני", "בתרא", "לשני", "קמא", "מה", "שני", "קמא", "חדש", "אף", "שני", "בתרא", "חדש"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev readsMonth (dayWouldBeExplicit weekdayUnattested : Bool) : Bool := dayWouldBeExplicit && weekdayUnattested

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "ר\"א", "מהכא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 6 = ["שני", "בחדש", "בהדיה", "הוה", "כתיב", "ביה"]) ∧
    (readsMonth true true = true ∧ readsMonth false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 42).take 5 = ["דלא", "אשכחן", "שני", "בשבת", "דכתיב"]) ∧
    (readsMonth d false = false ∧ readsMonth true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SecondMonthOfTheReign
