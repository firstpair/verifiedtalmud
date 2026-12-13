import VerifiedTalmud.Catalog
/-! 84a:18. Only the two comparisons stated by Rav Ashi in this derivation. -/
namespace Talmud.AshiAnalogyAxes
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "(דברים", "כב,", "כט)", "מתחת", "אשר", "ענה", "יליף", "ליה", "אדם", "מאדם", "ונזיקין", "מנזיקין"]

def named (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 3 = ["אמר", "רב", "אשי"]) else
  false
def paired (human injury : Bool) := human && injury

theorem both (h i : Bool) :
    named «rav-ashi» = true ∧
    (words.drop 12).take 4 = ["אדם", "מאדם", "ונזיקין", "מנזיקין"] ∧
    (paired h i = true ↔ h = true ∧ i = true) := by
  cases h <;> cases i <;> decide

theorem oneFeature (h : Bool) :
    named «rav-ashi» = true ∧
    (words.drop 7).take 3 = ["מתחת", "אשר", "ענה"] ∧
    (words.drop 10).take 2 = ["יליף", "ליה"] ∧
    (paired h false = false ∧ paired false h = false) := by
  cases h <;> decide

end Talmud.AshiAnalogyAxes
