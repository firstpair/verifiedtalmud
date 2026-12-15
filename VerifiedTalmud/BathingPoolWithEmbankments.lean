import VerifiedTalmud.Catalog
/-! 41a:1. In water without embankments, which looks like a river or sea. The first flag says it is water, the second that it has embankments. It had embankments and looked like a vessel. Rabbi Abbahu is named only in the English, so he is not listed. -/
namespace Talmud.BathingPoolWithEmbankments
open Catalog

def words : List String := ["דלית", "ליה", "גידודי", "הא", "דאית", "ליה", "גידודי:"]

abbrev forbiddenPool (water hasEmbankments : Bool) : Bool := water && !hasEmbankments

theorem textualCase (e : Bool) :
    ((words.drop 0).take 3 = ["דלית", "ליה", "גידודי"]) ∧
    (forbiddenPool true false = true ∧ forbiddenPool false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w : Bool) :
    ((words.drop 3).take 3 = ["הא", "דאית", "ליה"]) ∧
    (forbiddenPool w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BathingPoolWithEmbankments
