import VerifiedTalmud.Catalog
/-! 81a:3. The number is how many threads the piece can cut at once. The tanna sets the measure at two threads. The flags mark that the glass can scrape a bobbin and that it can cut two threads. The mishna measures by scraping. -/
namespace Talmud.GlassToCutTwoThreads
open Catalog

def words : List String := ["זכוכית", "כדי", "לגרור", "בו:", "תנא", "סכוכית", "כדי", "לפצוע", "בה", "שני", "נימין", "כאחת:"]

abbrev cutsEnough (threads : Nat) : Bool := threads ≥ 2
abbrev mishnaMeasure (canScrape cutsTwo : Bool) : Bool := canScrape

theorem textualCase  :
    ((words.drop 5).take 7 = ["סכוכית", "כדי", "לפצוע", "בה", "שני", "נימין", "כאחת:"]) ∧
    (cutsEnough 2 = true ∧ cutsEnough 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s c : Bool) :
    ((words.drop 0).take 4 = ["זכוכית", "כדי", "לגרור", "בו:"]) ∧
    (mishnaMeasure s c = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.GlassToCutTwoThreads
