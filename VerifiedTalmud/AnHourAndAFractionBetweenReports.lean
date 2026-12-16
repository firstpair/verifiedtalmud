import VerifiedTalmud.Catalog
/-! 12a:1. The discussion on 11b places the incident near the end of hour three or the start of hour five. A positive fraction shorter than an hour is measured in the same small units as the hour. If the earlier report is accurate, the other witness alone can err by the full interval. This is one of the proposed reconstructions. -/
namespace Talmud.AnHourAndAFractionBetweenReports
open Catalog

def words : List String := ["וחד", "מינייהו", "קטעי", "שעה", "ומשהו"]

abbrev gap312 (hour fraction : Nat) := hour + fraction

theorem textualCase (h f : Nat) :
    ((words.drop 0).take 5 = ["וחד", "מינייהו", "קטעי", "שעה", "ומשהו"]) ∧
    (0 < f → f < h → h < gap312 h f ∧ gap312 h f < 2*h) := by
  refine ⟨by decide, ?_⟩
  unfold gap312
  omega

theorem consequence (a b h f : Nat) :
    ((words.drop 0).take 5 = ["וחד", "מינייהו", "קטעי", "שעה", "ומשהו"]) ∧
    (b = a + gap312 h f → b - a = h + f) := by
  refine ⟨by decide, ?_⟩
  unfold gap312
  omega

end Talmud.AnHourAndAFractionBetweenReports
