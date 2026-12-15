import VerifiedTalmud.Catalog
/-! 19b:21. Compare entry by itself with entry qualified by approach for service. The broader reading is the rejected possibility. Restrict attention to the distinction posed here. Both readings retain purposeful entry. -/
namespace Talmud.EntryWithoutServiceAndTheSecondPhrase
open Catalog

def words : List String := ["ואידך", "נמי", "הא", "כתיב", "בגשתם", "אי", "כתיב", "בבואם", "ולא", "כתיב", "בגשתם", "הוה", "אמינא", "אפילו", "אביאה", "ריקנית"]

abbrev applies69 (qualified service : Bool) := !qualified || service

theorem textualCase (s : Bool) :
    ((words.drop 5).take 11 = ["אי", "כתיב", "בבואם", "ולא", "כתיב", "בגשתם", "הוה", "אמינא", "אפילו", "אביאה", "ריקנית"]) ∧
    ((applies69 false s ≠ applies69 true s) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (q : Bool) :
    ((words.drop 2).take 3 = ["הא", "כתיב", "בגשתם"] ∧
     (words.drop 13).take 3 = ["אפילו", "אביאה", "ריקנית"]) ∧
    (applies69 q true = true ∧ (applies69 q false = false ↔ q = true)) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.EntryWithoutServiceAndTheSecondPhrase
