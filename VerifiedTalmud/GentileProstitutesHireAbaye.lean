import VerifiedTalmud.Catalog
/-! 56b:3–5. Her hire is forbidden for the altar, since betrothal does not take effect with her, and a priest who has relations with her is not flogged, since her child is not counted as his seed. The analogy of “abomination” limits the hire prohibition to a woman with whom betrothal does not take effect; a Jewish prostitute, with whom it does, gives permitted hire. -/
namespace Talmud.GentileProstitutesHireAbaye
open Catalog

def paragraph3 : List String := ["כדאביי", "דאמר", "אביי", "זונה", "כותית", "אתננה", "אסור", "וכהן", "הבא", "עליה", "אינו", "לוקה", "משום", "לא", "יחלל", "זרעו", "זונה", "ישראלית", "אתננה", "מותר", "וכהן", "הבא", "עליה", "לוקה", "משום", "לא", "יחלל", "זרעו"]
def paragraph4 : List String := ["זונה", "כותית", "אתננה", "אסור", "גמר", "(דברים", "כג,", "יט)", "תועבה", "(ויקרא", "יח,", "כט)", "תועבה", "מעריות"]
def paragraph5 : List String := ["מה", "עריות", "דלא", "תפסי", "בהו", "קדושי", "אף", "זונה", "בהך", "דלא", "תפסי", "בה", "קדושי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev hireForbidden (betrothalTakes isHire : Bool) := isHire && !betrothalTakes
abbrev flogged (childIsHis isPriest : Bool) := isPriest && childIsHis

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["דאמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 9 = ["זונה", "כותית", "אתננה", "אסור", "וכהן", "הבא", "עליה", "אינו", "לוקה"]) ∧
    (hireForbidden false true = true ∧ flogged false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 42).take 6 = ["מה", "עריות", "דלא", "תפסי", "בהו", "קדושי"]) ∧
    (hireForbidden c true = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GentileProstitutesHireAbaye
