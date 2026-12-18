import VerifiedTalmud.Catalog
/-! 6b:14. Model the closing instruction after Jehoshaphat’s warning by restricting the decision rule to the available record. Hold that rule fixed. Two applications of the same rule can differ only if the available information differs. This implication does not require that every difference change a verdict. -/
namespace Talmud.JehoshaphatAndTheLimitsOfJudgment
open Catalog

def words : List String := ["ויהו", "הדיינין", "יודעין", "את", "מי", "הן", "דנין", "ולפני", "מי", "הן", "דנין", "ומי", "עתיד", "ליפרע", "מהן", "שנא'", "(תהלים", "פב,", "א)", "אלהים", "נצב", "בעדת", "אל", "וכן", "ביהושפט", "הוא", "אומר", "(דברי", "הימים", "ב", "יט,", "ו)", "ויאמר", "אל", "השופטים", "ראו", "מה", "אתם", "עושים", "כי", "לא", "לאדם", "תשפטו", "כי", "(אם)", "לה'", "שמא", "יאמר", "הדיין", "מה", "לי", "בצער", "הזה", "ת\"ל", "עמכם", "בדבר", "משפט", "אין", "לו", "לדיין", "אלא", "מה", "שעיניו", "רואות"]

abbrev ruling1705 (decideCase : Nat → Bool) (visible _hidden : Nat) := decideCase visible

def inPassage (p : Person) : Bool :=
  if p = «yehoshafat» then decide ((words.drop 24).take 1 = ["ביהושפט"]) else
  false

theorem textualCase (f : Nat → Bool) (v a b : Nat) :
    (inPassage «yehoshafat» = true ∧
     (words.drop 57).take 7 = ["אין", "לו", "לדיין", "אלא", "מה", "שעיניו", "רואות"]) ∧
    (ruling1705 f v a = ruling1705 f v b) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (f : Nat → Bool) (v w a b : Nat) :
    (inPassage «yehoshafat» = true ∧
     (words.drop 35).take 4 = ["ראו", "מה", "אתם", "עושים"] ∧
     (words.drop 54).take 3 = ["עמכם", "בדבר", "משפט"]) ∧
    (ruling1705 f v a ≠ ruling1705 f w b → v ≠ w) := by
  refine ⟨by decide, ?_⟩
  intro h e; subst w; exact h rfl

end Talmud.JehoshaphatAndTheLimitsOfJudgment
