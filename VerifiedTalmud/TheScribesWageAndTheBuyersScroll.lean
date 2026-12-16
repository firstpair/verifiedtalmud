import VerifiedTalmud.Catalog
/-! 54b:19. The buyer holds the scroll. The scribe’s admission about the parchment costs him his wage. The ruling rules out crediting that admission for the wage alone. For this particular defect, the implication with its premise established forces credibility concerning the scroll. The converse is not assumed. -/
namespace Talmud.TheScribesWageAndTheBuyersScroll
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דר'", "אבהו", "א\"ל", "ס\"ת", "שכתבתי", "לפלוני", "גוילין", "שלו", "לא", "עיבדתים", "לשמן", "א\"ל", "ספר", "תורה", "ביד", "מי", "א\"ל", "ביד", "לוקח", "אמר", "לו", "מתוך", "שאתה", "נאמן", "להפסיד", "שכרך", "אתה", "נאמן", "להפסיד", "ספר", "תורה"]

abbrev inference170 (wage scroll : Bool) := wage = true → scroll = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 4).take 1 = ["אבהו"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 5 = ["גוילין", "שלו", "לא", "עיבדתים", "לשמן"] ∧
     (words.drop 20).take 2 = ["ביד", "לוקח"] ∧
     (words.drop 24).take 10 = ["מתוך", "שאתה", "נאמן", "להפסיד", "שכרך", "אתה", "נאמן", "להפסיד", "ספר", "תורה"]) ∧
    (¬ inference170 w s ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 24).take 10 = ["מתוך", "שאתה", "נאמן", "להפסיד", "שכרך", "אתה", "נאמן", "להפסיד", "ספר", "תורה"]) ∧
    ((inference170 true s ↔ s = true) ∧ inference170 false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheScribesWageAndTheBuyersScroll
