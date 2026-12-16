import VerifiedTalmud.Catalog
/-! 15a:14. The question concerns a missing comparison. In the restoration on 15b both the elders and the vote at Usha classify the etrog by picking for tithes. The flags record whether each event fell in the year in question. For the Sabbatical Year the elders use formation and Usha uses picking. Different years of formation and picking can now matter. -/
namespace Talmud.TheMissingSabbaticalYearClause
open Catalog

def words : List String := ["שביעית", "מאן", "דכר", "שמיה"]

abbrev elders801 (sabbatical formed picked : Bool) := if sabbatical then formed else picked
abbrev usha801 (picked : Bool) := picked

theorem textualCase (f p : Bool) :
    ((words.drop 0).take 4 = ["שביעית", "מאן", "דכר", "שמיה"]) ∧
    (elders801 false f p = usha801 p) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (s f p : Bool) :
    ((words.drop 0).take 4 = ["שביעית", "מאן", "דכר", "שמיה"]) ∧
    (elders801 s f p ≠ usha801 p ↔ s = true ∧ f ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases p <;> decide

end Talmud.TheMissingSabbaticalYearClause
