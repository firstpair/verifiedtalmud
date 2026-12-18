import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:15. Rav gives Rabbi and Daniel as separate examples depending on the living or departed alternative.
MODEL: Test whether a proposed example matches its branch. Assume the alternatives are exclusive. Do not identify either figure as the Messiah.
-/
namespace Talmud.LivingDepartedExamples
open Catalog

def test (v w : Person) (l : Prop) := v=«rav» ∧ ((l ∧ w=«rabi») ∨ (¬l ∧ w=«daniel»))

def attribution15 : List String := ["אמר", "רב", "נחמן", "אי", "מן", "חייא", "הוא", "כגון", "אנא", "שנאמר", "(ירמיהו", "ל,", "כא)", "והיה", "אדירו", "ממנו", "ומושלו", "מקרבו", "יצא", "אמר", "רב", "אי", "מן", "חייא", "הוא", "כגון", "רבינו", "הקדוש", "אי", "מן", "מתיא", "הוא", "כגון", "דניאל", "איש", "חמודות"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution15.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «jeremiah» then decide ((attribution15.drop 10).take 3 = ["(ירמיהו", "ל,", "כא)"]) else
  false

theorem criterion (l : Prop) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «jeremiah» = true) ∧
    ((test «rav» «rabi» l ∨ test «rav» «daniel» l) ∧ ¬(test «rav» «rabi» l ∧ test «rav» «daniel» l)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rabi»,«daniel»] at * <;> grind

theorem boundary (l : Prop) (x : Person) (q : test «rav» x l) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «jeremiah» = true) ∧
    (¬test «rav» x (¬l) ∧ (x=«daniel» ↔ ¬l)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rabi»,«daniel»] at * <;> grind

end Talmud.LivingDepartedExamples
