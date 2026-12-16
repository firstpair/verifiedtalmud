import VerifiedTalmud.Catalog
/-! 32a:7. Record initial permission for a shoe first and retention of the established sandal practice second. The preceding versions vary the first coordinate only. Assume the accepted closed form must be preserved. Among the alternatives considered, changing the paragraph form conflicts with that premise while the spacing reading leaves it intact. -/
namespace Talmud.TheCommonCustomAndTheSpacingInference
open Catalog

def words : List String := ["ואמרינן", "מאי", "בינייהו", "מנעל", "לכתחילה", "איכא", "בינייהו", "אלא", "לאו", "שמע", "מינה", "אריוח", "ש\"מ"]

abbrev version178 (shoe : Bool) := (shoe,true)
abbrev compatible178 (closed changesForm : Bool) := !(closed && changesForm)

theorem textualCase (s : Bool) :
    ((words.drop 1).take 6 = ["מאי", "בינייהו", "מנעל", "לכתחילה", "איכא", "בינייהו"]) ∧
    ((version178 s).1 ≠ (version178 (!s)).1 ∧ (version178 s).2 = (version178 (!s)).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    ((words.drop 7).take 6 = ["אלא", "לאו", "שמע", "מינה", "אריוח", "ש\"מ"]) ∧
    (compatible178 true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheCommonCustomAndTheSpacingInference
