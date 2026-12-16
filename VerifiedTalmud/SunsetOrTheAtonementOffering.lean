import VerifiedTalmud.Catalog
/-! 74b:3. Hold immersion and the other prerequisites fixed. Under this reading eating teruma is possible at sunset while the offering is outstanding. The challenge tests a stricter endpoint without deciding between the two readings. -/
namespace Talmud.SunsetOrTheAtonementOffering
open Catalog

def words : List String := ["וממאי", "דהאי", "עד", "אשר", "יטהר", "עד", "דאיכא", "הערב", "שמש", "אימא", "עד", "דמייתי", "כפרה"]

abbrev permitted108 (requireOffering sunset offered : Bool) := sunset && (!requireOffering || offered)

theorem textualCase (o : Bool) :
    ((words.drop 5).take 4 = ["עד", "דאיכא", "הערב", "שמש"]) ∧
    (permitted108 false true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s o : Bool) :
    ((words.drop 9).take 4 = ["אימא", "עד", "דמייתי", "כפרה"]) ∧
    (permitted108 true s o ≠ permitted108 false s o ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.SunsetOrTheAtonementOffering
