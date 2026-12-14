import VerifiedTalmud.Catalog
/-! 46a:14–16. The first flag marks leaving the body overnight, the second a delay for its honor. Rabbi Meir, in the next paragraph, reads “a curse of God” as divine distress at the blood even of the wicked. The prohibition extends to every dead person, but a delay for the dead man’s honor is no transgression. -/
namespace Talmud.LeavingTheBodyOvernight
open Catalog

def paragraph14 : List String := ["ומתירין", "אותו", "מיד", "ואם", "לן", "עובר", "עליו", "בלא", "תעשה", "שנאמר", "(דברים", "כא,", "כג)", "לא", "תלין", "נבלתו", "על", "העץ", "כי", "קבר", "תקברנו", "כי", "קללת", "אלהים", "תלוי", "וגו'", "כלומר", "מפני", "מה", "זה", "תלוי", "מפני", "שבירך", "את", "השם", "ונמצא", "שם", "שמים", "מתחלל"]
def paragraph15 : List String := ["אמר", "רבי", "מאיר", "בשעה", "שאדם", "מצטער", "שכינה", "מה", "לשון", "אומרת", "קלני", "מראשי", "קלני", "מזרועי", "אם", "כן", "המקום", "מצטער", "על", "דמן", "של", "רשעים", "שנשפך", "קל", "וחומר", "על", "דמן", "של", "צדיקים"]
def paragraph16 : List String := ["ולא", "זו", "בלבד", "אמרו", "אלא", "כל", "המלין", "את", "מתו", "עובר", "בלא", "תעשה", "הלינהו", "לכבודו", "להביא", "לו", "ארון", "ותכריכים", "אינו", "עובר", "עליו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev transgresses (leftOvernight forItsHonor : Bool) := leftOvernight && !forItsHonor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 41).take 1 = ["מאיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["ומתירין", "אותו", "מיד", "ואם", "לן", "עובר", "עליו", "בלא", "תעשה"]) ∧
    (transgresses true false = true ∧ transgresses false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 80).take 9 = ["הלינהו", "לכבודו", "להביא", "לו", "ארון", "ותכריכים", "אינו", "עובר", "עליו"]) ∧
    (transgresses l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LeavingTheBodyOvernight
