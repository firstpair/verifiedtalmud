import VerifiedTalmud.Catalog
/-! 66a:4. Zero denotes attribution to a wound at the specified site. The list records textual grounds without imposing priority. One denotes the fixed cycle. The two conditional clauses are recorded separately. -/
namespace Talmud.SeparateGroundsOfAttributionInNiddah
open Catalog

def words : List String := ["ואם", "יש", "לה", "מכה", "באותו", "מקום", "תולה", "במכתה", "ואם", "יש", "לה", "וסת", "תולה", "בוסתה"]

abbrev grounds115 (wound cycle : Bool) := (if wound then [0] else []) ++ (if cycle then [1] else [])

theorem textualCase (w c : Bool) :
    ((words.drop 0).take 8 = ["ואם", "יש", "לה", "מכה", "באותו", "מקום", "תולה", "במכתה"]) ∧
    (0 ∈ grounds115 w c ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (w c : Bool) :
    ((words.drop 8).take 6 = ["ואם", "יש", "לה", "וסת", "תולה", "בוסתה"]) ∧
    (grounds115 w c = [1] ↔ w = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.SeparateGroundsOfAttributionInNiddah
