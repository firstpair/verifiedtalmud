import VerifiedTalmud.Catalog
/-! 9b:9–11. Compare Abaye’s exclusion of a disputed construction with Rav Safra’s willingness to use Shimon’s six-brother example. Consider constructions proposed under Shimon and test whether the Sages also permit them. -/
namespace Talmud.SixBrothersAndTheDisputedScenario
open Catalog

def paragraph9 : List String := ["ואביי", "מתרגם", "אף", "בתו", "מאנוסתו", "כיון", "דאשכוחי", "משכחת", "לה", "אי", "בעיא", "מן", "האונסין", "תהוי", "[אי", "בעיא", "מן", "הנשואין", "תהוי]", "אבל", "אשת", "אחיו", "שלא", "היה", "בעולמו", "לא", "מאי", "טעמא"]
def paragraph10 : List String := ["כיון", "דלר\"ש", "הוא", "דמשכחת", "לה", "לרבנן", "לא", "משכחת", "לה", "בפלוגתא", "לא", "קא", "מיירי"]
def paragraph11 : List String := ["ורב", "ספרא", "מתרגם", "אף", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ומשכחת", "לה", "בשיתא", "אחים", "ואליבא", "דר'", "שמעון"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev includedCase (safra shimon sages : Bool) := shimon && (safra || sages)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 1 = ["דלר\"ש"]) else
  if p = «rav-safra» then decide ((words.drop 41).take 2 = ["ורב", "ספרא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 0).take 2 = ["ואביי", "מתרגם"] ∧
     (words.drop 28).take 9 = ["כיון", "דלר\"ש", "הוא", "דמשכחת", "לה", "לרבנן", "לא", "משכחת", "לה"] ∧
     (words.drop 41).take 9 = ["ורב", "ספרא", "מתרגם", "אף", "אשת", "אחיו", "שלא", "היה", "בעולמו"]) ∧
    (includedCase false true false = false ∧ includedCase true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 37).take 4 = ["בפלוגתא", "לא", "קא", "מיירי"] ∧
     (words.drop 50).take 7 = ["ומשכחת", "לה", "בשיתא", "אחים", "ואליבא", "דר'", "שמעון"]) ∧
    (includedCase true s a ≠ includedCase false s a ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.SixBrothersAndTheDisputedScenario
