import VerifiedTalmud.Catalog
/-! 124a:18. The attached flesh reaches an olive-bulk. A projecting strand and the corresponding protective hair are alternative contact routes. For the stated amount, the strand and the hair each transmit on their own. Exchanging their indicators leaves the decision unchanged. -/
namespace Talmud.ContactWithTheStrandOrTheOppositeHair
open Catalog

def words : List String := ["מתני׳", "עור", "שיש", "עליו", "כזית", "בשר", "הנוגע", "בציב", "היוצא", "ממנו", "ובשערה", "שכנגדו", "טמא"]

abbrev contact154 (ample strand hair : Bool) := ample && (strand || hair)

theorem textualCase (s h : Bool) :
    ((words.drop 1).take 5 = ["עור", "שיש", "עליו", "כזית", "בשר"] ∧
     (words.drop 6).take 7 = ["הנוגע", "בציב", "היוצא", "ממנו", "ובשערה", "שכנגדו", "טמא"]) ∧
    (contact154 true s h = true ↔ s = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (s h : Bool) :
    ((words.drop 6).take 7 = ["הנוגע", "בציב", "היוצא", "ממנו", "ובשערה", "שכנגדו", "טמא"]) ∧
    (contact154 true s h = contact154 true h s ∧ contact154 true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.ContactWithTheStrandOrTheOppositeHair
