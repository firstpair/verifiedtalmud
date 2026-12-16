import VerifiedTalmud.Catalog
/-! 13b:26. Expand the abbreviated citation according to Rabbi Meir. At a break respect suffices even in the absence of fear. The cited distinction permits initiating for fear even within a paragraph. Replies are outside this comparison. -/
namespace Talmud.GreetingAtParagraphBreaks
open Catalog

def words : List String := ["ובפרקים", "שואל", "וכו'"]

abbrev initiate543 (atBreak respect fear : Bool) := fear || (atBreak && respect)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 1 = ["ובפרקים"]) ∧
    (initiate543 b true false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 1).take 2 = ["שואל", "וכו'"]) ∧
    (initiate543 b false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GreetingAtParagraphBreaks
