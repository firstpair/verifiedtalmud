import VerifiedTalmud.Catalog
/-! 32a:11. The described position and shape must both be present for this particular test. Other grounds are outside its scope. With both features fixed, use the continuation on 32b. Rav Huna explains that salting can remove the trace, so absence matters only on an unsalted hide. -/
namespace Talmud.TheTraceOnTheHide
open Catalog

def words : List String := ["ועורות", "לבובין:", "תנו", "רבנן", "איזהו", "עור", "לבוב", "כל", "שקרוע", "כנגד", "הלב", "וקדור", "כמין", "ארובה", "יש", "עליו", "קורט", "דם", "אסור"]

abbrev evidence465 (position shape trace salted : Bool) := position && shape && (trace || salted)

theorem textualCase (p s : Bool) :
    ((words.drop 7).take 7 = ["כל", "שקרוע", "כנגד", "הלב", "וקדור", "כמין", "ארובה"]) ∧
    (evidence465 p s true false = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 14).take 5 = ["יש", "עליו", "קורט", "דם", "אסור"]) ∧
    (evidence465 true true true s ≠ evidence465 true true false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheTraceOnTheHide
