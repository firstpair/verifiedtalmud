import VerifiedTalmud.Catalog
/-! 68b:14–15. A story offered as an illustration presupposes a stated rule. The flags record whether the rule and the story appear. The emended Mishnah states the dispute before Rabban Gamliel’s story. -/
namespace Talmud.SadduceeStoryWithoutRule
open Catalog

def paragraph14 : List String := ["אמר", "רבן", "גמליאל", "מעשה", "בצדוקי", "אחד", "שהיה", "דר", "עמנו:", "צדוקי", "מאן", "דכר", "שמיה"]
def paragraph15 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "צדוקי", "הרי", "הוא", "כנכרי", "ורבן", "גמליאל", "אומר", "צדוקי", "אינו", "כנכרי", "ואמר", "רבן", "גמליאל", "מעשה", "בצדוקי", "אחד", "שהיה", "דר", "עמנו", "במבוי", "בירושלים", "ואמר", "לנו", "אבא", "מהרו", "והוציאו", "את", "הכלים", "למבוי", "עד", "שלא", "יוציא", "ויאסר", "עליכם"]

def words : List String := paragraph14 ++ paragraph15
abbrev puzzling (ruleStated storyTold : Bool) := storyTold && !ruleStated

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 1 = ["גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 30).take 6 = ["מעשה", "בצדוקי", "אחד", "שהיה", "דר", "עמנו"] ∧
     (words.drop 9).take 4 = ["צדוקי", "מאן", "דכר", "שמיה"]) ∧
    (puzzling r true = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 13).take 4 = ["חסורי", "מיחסרא", "והכי", "קתני"] ∧
     (words.drop 21).take 6 = ["ורבן", "גמליאל", "אומר", "צדוקי", "אינו", "כנכרי"]) ∧
    (puzzling true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SadduceeStoryWithoutRule
