import VerifiedTalmud.Catalog
/-! 92b:1. The first flags denote writing the specified contract and weighing human flesh in the market. With honor assumed, both must be absent. The two abstentions leave honoring Torah as a separate condition. -/
namespace Talmud.ThreePracticesInTheList
open Catalog

def words : List String := ["שאין", "כותבין", "כתובה", "לזכרים", "ואחת", "שאין", "שוקלין", "בשר", "המת", "במקולין", "ואחת", "שמכבדין", "את", "התורה:"]

abbrev kept592 (contract weighed honor : Bool) := !contract && !weighed && honor

theorem textualCase (c w : Bool) :
    ((words.drop 0).take 4 = ["שאין", "כותבין", "כתובה", "לזכרים"] ∧
     (words.drop 4).take 6 = ["ואחת", "שאין", "שוקלין", "בשר", "המת", "במקולין"]) ∧
    (kept592 c w true = true ↔ c = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (h : Bool) :
    ((words.drop 10).take 4 = ["ואחת", "שמכבדין", "את", "התורה:"]) ∧
    (kept592 false false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreePracticesInTheList
