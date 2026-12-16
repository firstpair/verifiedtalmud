import VerifiedTalmud.Catalog
/-! 84b:1. Continue Rabbi Yirmeya’s case from 84a. Disqualification and fitness to eat yield opposite decisions about the bone prohibition. The two tests coincide exactly on agreement between validity and edibility. -/
namespace Talmud.ValidityAndFitnessInTheImpureOffering
open Catalog

def words : List String := ["האי", "פסול", "למ\"ד", "ראוי", "לאכילה", "האי", "נמי", "ראוי", "לאכילה", "הוא"]

abbrev applies205 (byFood valid edible : Bool) := if byFood then edible else valid

theorem textualCase  :
    ((words.drop 0).take 2 = ["האי", "פסול"] ∧
     (words.drop 5).take 5 = ["האי", "נמי", "ראוי", "לאכילה", "הוא"]) ∧
    (applies205 false false true = false ∧ applies205 true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v e : Bool) :
    ((words.drop 2).take 3 = ["למ\"ד", "ראוי", "לאכילה"]) ∧
    (applies205 true v e = applies205 false v e ↔ v = e) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

end Talmud.ValidityAndFitnessInTheImpureOffering
