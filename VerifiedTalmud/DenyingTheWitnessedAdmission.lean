import VerifiedTalmud.Catalog
/-! 29b:1. Continue Abaye’s case on 29a. Hidden witnesses heard the admission. Only a denial that it occurred contradicts their evidence. Track only the disqualification explained in the translation. With an outright denial, evidence of the admission defeats reliance on the oath. -/
namespace Talmud.DenyingTheWitnessedAdmission
open Catalog

def words : List String := ["לא", "היו", "דברים", "מעולם", "הוחזק", "כפרן"]

abbrev falseDenial221 (witnessed deniesWords : Bool) := witnessed && deniesWords
abbrev oath221 (w d : Bool) := !falseDenial221 w d

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["לא", "היו", "דברים", "מעולם"] ∧
     (words.drop 4).take 2 = ["הוחזק", "כפרן"]) ∧
    (falseDenial221 true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    ((words.drop 4).take 2 = ["הוחזק", "כפרן"]) ∧
    (oath221 w true = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DenyingTheWitnessedAdmission
