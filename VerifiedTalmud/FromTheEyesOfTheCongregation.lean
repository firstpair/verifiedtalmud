import VerifiedTalmud.Catalog
/-! 5b:3. The challenge confines the verses themselves to the idolatry case. The second flag enables the proposed transfer. The verbal analogy connects the two occurrences of the expression about the eyes of the congregation. This models the range of this derivation only. -/
namespace Talmud.FromTheEyesOfTheCongregation
open Catalog

def words : List String := ["והא", "כי", "כתיבי", "הני", "קראי", "בעבודת", "כוכבים", "הוא", "דכתיבי", "ילפינן", "מעיני", "מעיני:"]

abbrev source623 (idolatry analogy : Bool) := idolatry || analogy

theorem textualCase (i : Bool) :
    ((words.drop 0).take 9 = ["והא", "כי", "כתיבי", "הני", "קראי", "בעבודת", "כוכבים", "הוא", "דכתיבי"]) ∧
    (source623 i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 9).take 3 = ["ילפינן", "מעיני", "מעיני:"]) ∧
    (source623 i true ≠ source623 i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FromTheEyesOfTheCongregation
