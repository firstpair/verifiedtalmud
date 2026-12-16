import VerifiedTalmud.Catalog
/-! 76b:9. The two categories are represented as predicates for membership in the mishna’s list. The translation specifies participation in the city’s idolatry. With the independent first ground absent, the gloss requires participation as well as residence. This test compares categories only. -/
namespace Talmud.TwoEntriesInTheJudicialList
open Catalog

def words : List String := ["מתני'", "ואלו", "הנהרגין", "הרוצח", "ואנשי", "עיר", "הנדחת"]

abbrev listed819 (murder city participated : Bool) := murder || (city && participated)

theorem textualCase (m c p : Bool) :
    ((words.drop 3).take 4 = ["הרוצח", "ואנשי", "עיר", "הנדחת"]) ∧
    (listed819 m c p ≠ m ↔ m = false ∧ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> cases p <;> decide

theorem consequence (c p : Bool) :
    ((words.drop 4).take 3 = ["ואנשי", "עיר", "הנדחת"]) ∧
    (listed819 false c p = true ↔ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.TwoEntriesInTheJudicialList
