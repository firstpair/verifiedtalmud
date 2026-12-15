import VerifiedTalmud.Catalog
/-! 45b:13. The first flag marks a cut of most of the meninges, the second most of the brain. On this view a cut of most of the meninges counts all the more. The third flag marks the unresolved point, whether a cut of most of the brain also counts on this view. Without a cut of the meninges, the result depends on that open question. -/
namespace Talmud.MajorityOfBrainOrOfMeninges
open Catalog

def words : List String := ["מאן", "דאמר", "רוב", "מוחו", "כ\"ש", "רוב", "עורו", "למאן", "דאמר", "רוב", "עורו", "רוב", "מוחו", "מאי"]

abbrev tereifaBrainView (meningesCut brainCut : Bool) : Bool := meningesCut || brainCut
abbrev tereifaSkinView (meningesCut brainCut brainCounts : Bool) : Bool := meningesCut || (brainCut && brainCounts)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 4 = ["מאן", "דאמר", "רוב", "מוחו"]) ∧
    (tereifaBrainView true b = true ∧ tereifaBrainView false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b k : Bool) :
    ((words.drop 7).take 7 = ["למאן", "דאמר", "רוב", "עורו", "רוב", "מוחו", "מאי"]) ∧
    (tereifaSkinView false true k = k ∧ tereifaSkinView true b k = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

end Talmud.MajorityOfBrainOrOfMeninges
