import VerifiedTalmud.Catalog
/-! 159a:5–7. The first flag marks the witness himself as opposed to others, the second that he became a robber. He may not, though others may confirm it. The first flag marks the witness himself, the second that the land fell to him as heir. He may not confirm his signature, though others may. -/
namespace Talmud.DifficultRulingsInMonetaryLaw
open Catalog

def paragraph5 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "היה", "יודע", "לו", "עדות", "בשטר", "עד", "שלא", "נעשה", "גזלן", "ונעשה", "גזלן", "הוא", "אינו", "מעיד", "על", "כתב", "ידו", "אבל", "אחרים", "מעידין", "השתא", "איהו", "לא", "מהימן", "אחריני", "מהימני", "וזו", "היא", "שקשה", "בדיני", "ממונות"]
def paragraph6 : List String := ["מאי", "קושיא", "דלמא", "כגון", "שהוחזק", "כתב", "ידו", "בב\"ד"]
def paragraph7 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "היה", "יודע", "לו", "עדות", "בשטר", "עד", "שלא", "תפול", "לו", "בירושה", "הוא", "אינו", "יכול", "לקיים", "כתב", "ידו", "אבל", "אחרים", "יכולין", "לקיים", "כתב", "ידו", "ומאי", "קושיא", "דלמא", "הכא", "נמי", "כגון", "שהוחזק", "כתב", "ידו", "בב\"ד"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayTestify (selfSigned becameRobber : Bool) : Bool := !(selfSigned && becameRobber)
abbrev mayConfirm (selfSigned nowHeir : Bool) : Bool := !(selfSigned && nowHeir)

theorem textualCase (r : Bool) :
    ((words.drop 16).take 9 = ["הוא", "אינו", "מעיד", "על", "כתב", "ידו", "אבל", "אחרים", "מעידין"]) ∧
    (mayTestify true true = false ∧ mayTestify false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 59).take 12 = ["הוא", "אינו", "יכול", "לקיים", "כתב", "ידו", "אבל", "אחרים", "יכולין", "לקיים", "כתב", "ידו"]) ∧
    (mayConfirm true true = false ∧ mayConfirm s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DifficultRulingsInMonetaryLaw
