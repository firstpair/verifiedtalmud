import VerifiedTalmud.Catalog
/-! 50b:13–15. The first flag marks a half that was once fit for offering, the second the view of the school of Rabba bar Avuh that even piggul needs decay of form; the first half was fit, so it needs decay either way. ר"נ is Rav Naḥman, as the English has it. The flag marks that the priest could choose either half when dividing; with that choice and one half offered, each half was fit when divided, so both require decay of form. -/
namespace Talmud.HalvesThatDecayInForm
open Catalog

def paragraph13 : List String := ["א\"ל", "ר\"נ", "בשלמא", "ראשון", "איחזי", "להקרבה", "אלא", "שני", "למה", "ליה", "עיבור", "צורה", "מעיקרא", "לאיבוד", "קא", "אתי"]
def paragraph14 : List String := ["דאמר", "לך", "מני", "תנא", "דבי", "רבה", "בר", "אבוה", "הוא", "דאמר", "אפילו", "פיגול", "טעון", "עיבור", "צורה"]
def paragraph15 : List String := ["רב", "אשי", "אמר", "אפילו", "תימא", "רבנן", "כיון", "דבעידנא", "דפלגי", "בהו", "אי", "בעי", "האי", "מקריב", "ואי", "בעי", "האי", "מקריב", "מיחזא", "חזו:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev needsDecay (wasFit piggulRule : Bool) := wasFit || piggulRule
abbrev secondHalfFit (choiceAtDivision : Bool) (halvesOffered : Nat) : Bool := choiceAtDivision && halvesOffered == 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["א\"ל", "ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 4 = ["דבי", "רבה", "בר", "אבוה"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 4 = ["בשלמא", "ראשון", "איחזי", "להקרבה"]) ∧
    (needsDecay true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 37).take 8 = ["כיון", "דבעידנא", "דפלגי", "בהו", "אי", "בעי", "האי", "מקריב"]) ∧
    (secondHalfFit c 1 = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HalvesThatDecayInForm
