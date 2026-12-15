import VerifiedTalmud.Catalog
/-! 67b:8. Read the preposition with ger and retain the qualification concerning the gates. Track only the affirmative clause in this paragraph. None leaves the converse outside this fragment. -/
namespace Talmud.FitnessInTheResidentAlienClause
open Catalog

def words : List String := ["ור\"ש", "מאי", "טעמא", "דתניא", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבלה", "לגר", "אשר", "בשעריך", "כל", "הראויה", "לגר", "קרויה", "נבילה"]

abbrev cited := (words.drop 11).take 3
abbrev classified (fit : Bool) : Option Bool := if fit then some true else none

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ור\"ש", "מאי", "טעמא"] ∧
     (words.drop 7).take 7 = ["לא", "תאכלו", "כל", "נבלה", "לגר", "אשר", "בשעריך"]) ∧
    (cited = ["לגר","אשר","בשעריך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["כל", "הראויה", "לגר", "קרויה", "נבילה"]) ∧
    (classified f = some true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FitnessInTheResidentAlienClause
