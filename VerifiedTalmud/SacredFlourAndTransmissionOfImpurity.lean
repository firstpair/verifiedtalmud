import VerifiedTalmud.Catalog
/-! 36a:12. Fix the dry sacred flour’s own disqualification on contact. Model transmission by whether degrees of impurity are counted. Compare the two alternatives while leaving the dilemma undecided. Hold a subsequent susceptible recipient fixed. -/
namespace Talmud.SacredFlourAndTransmissionOfImpurity
open Catalog

def words : List String := ["בעי", "ר\"ש", "בן", "לקיש", "צריד", "של", "מנחות", "מונין", "בו", "ראשון", "ושני", "או", "אין", "מונין", "בו", "ראשון", "ושני", "כי", "מהניא", "חבת", "הקדש", "לאפסולי", "גופיה", "למימנא", "ביה", "ראשון", "ושני", "לא", "או", "דלמא", "לא", "שנא"]

abbrev disqualified (contact sacred : Bool) := contact && sacred
abbrev transmits (contact sacred countDegrees : Bool) := disqualified contact sacred && countDegrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["בעי", "ר\"ש", "בן", "לקיש", "צריד", "של", "מנחות"] ∧
     (words.drop 17).take 6 = ["כי", "מהניא", "חבת", "הקדש", "לאפסולי", "גופיה"]) ∧
    (disqualified true true = true ∧ transmits true true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 9 = ["למימנא", "ביה", "ראשון", "ושני", "לא", "או", "דלמא", "לא", "שנא"]) ∧
    (transmits c s true ≠ transmits c s false ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.SacredFlourAndTransmissionOfImpurity
