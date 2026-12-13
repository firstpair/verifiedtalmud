import VerifiedTalmud.Catalog
/-! 47b:3. Formalize only the question’s initial reading for a single witness. The inference requires testimony to be present. With a witness fixed it does. Without that premise absence of testimony also explains failure. -/
namespace Talmud.ContradictedSingleWitness
open Catalog

def words : List String := ["עד", "אחד", "אומר", "ראיתי", "את", "ההורג", "כו'", "טעמא", "דמכחיש", "ליה", "הא", "לא", "מכחיש", "ליה", "עד", "אחד", "מהימן"]

abbrev sufficient (testimony contradiction : Bool) := testimony = true ∧ contradiction = false

theorem textualCase (t : Bool) :
    ((words.drop 0).take 4 = ["עד", "אחד", "אומר", "ראיתי"] ∧
     (words.drop 10).take 7 = ["הא", "לא", "מכחיש", "ליה", "עד", "אחד", "מהימן"]) ∧
    ((sufficient t false ∧ ¬ sufficient t true) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t c : Bool) :
    ((words.drop 7).take 3 = ["טעמא", "דמכחיש", "ליה"] ∧
     (words.drop 14).take 3 = ["עד", "אחד", "מהימן"]) ∧
    (¬ sufficient t c ↔ t = false ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.ContradictedSingleWitness
