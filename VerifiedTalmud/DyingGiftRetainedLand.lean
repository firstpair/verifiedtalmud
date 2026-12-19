import VerifiedTalmud.Catalog
/-! 146b:3. The flag says whether some land retained. Void. -/
namespace Talmud.DyingGiftRetainedLand
open Catalog

def words : List String := ["מתני׳", "שכיב", "מרע", "שכתב", "כל", "נכסיו", "לאחרים", "ושייר", "קרקע", "כל", "שהוא", "מתנתו", "קיימת", "לא", "שייר", "קרקע", "כל", "שהוא", "אין", "מתנתו", "קיימת:"]

abbrev valid5092 (retained : Bool) : Bool := retained

theorem textualCase  :
    ((words.drop 7).take 6 = ["ושייר", "קרקע", "כל", "שהוא", "מתנתו", "קיימת"]) ∧
    (valid5092 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["לא", "שייר", "קרקע", "כל", "שהוא", "אין", "מתנתו", "קיימת:"]) ∧
    (valid5092 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DyingGiftRetainedLand
