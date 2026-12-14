import VerifiedTalmud.Catalog
/-! 33b:23. Mark a matter as fear of Heaven exactly when it belongs to the stated exception. Compare two matters independently. This classifies the paired cases under the maxim alone. It makes no further inference about human choice. -/
namespace Talmud.FearException
open Catalog

def words : List String := ["ואמר", "רבי", "חנינא", "הכל", "בידי", "שמים", "חוץ", "מיראת", "שמים", "שנאמר", "(דברים", "י,", "יב)", "ועתה", "ישראל", "מה", "ה'", "אלהיך", "שואל", "מעמך", "כי", "אם", "ליראה"]

abbrev heaven (fear : Bool) := !fear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 1 = ["חנינא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 6 = ["הכל", "בידי", "שמים", "חוץ", "מיראת", "שמים"]) ∧
    ((heaven a = true ∧ heaven b = true) ↔ (a || b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 3 = ["כי", "אם", "ליראה"]) ∧
    (heaven a ≠ heaven b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FearException
