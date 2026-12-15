import VerifiedTalmud.Catalog
/-! 47b:4. Treat acceptance of the principles as a predicate. A single dissenter suffices for the revised claim. Construct a logical counterexample with a hypothetical second authority. No historical assent is assigned to that authority. -/
namespace Talmud.RavsDissentAndTheScopeOfTheRules
open Catalog

def words : List String := ["אלא", "הכי", "קאמר", "הני", "כללי", "לאו", "ד\"ה", "נינהו", "דהא", "רב", "לית", "ליה", "הני", "כללי:"]

abbrev unanimous (authority accepts : Person → Prop) := ∀ p, authority p → accepts p

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  false

theorem textualCase (authority accepts : Person → Prop) (member : authority «rav») (h : ¬ accepts «rav») :
    (inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["הני", "כללי", "לאו", "ד\"ה", "נינהו"]) ∧
    (¬ unanimous authority accepts) := by
  refine ⟨by decide, ?_⟩
  exact fun all => h (all «rav» member)

theorem consequence (other : Person) (h : other ≠ «rav») :
    (inPassage «rav» = true ∧
     (words.drop 8).take 6 = ["דהא", "רב", "לית", "ליה", "הני", "כללי:"]) ∧
    (∃ accepts : Person → Prop, ¬ accepts «rav» ∧ accepts other) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun p => p ≠ «rav», fun ne => ne rfl, h⟩

end Talmud.RavsDissentAndTheScopeOfTheRules
