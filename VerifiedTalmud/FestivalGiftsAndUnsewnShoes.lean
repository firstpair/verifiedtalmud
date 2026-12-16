import VerifiedTalmud.Catalog
/-! 60b:1. Fix garments usable on the festival and take the other category to be footwear. Both sewn and unsewn garments can be sent. Within these cases either a spiked sandal or unfinished footwear fails the gift test. Assume no further impediments. -/
namespace Talmud.FestivalGiftsAndUnsewnShoes
open Catalog

def words : List String := ["(משלחין", "כלים", "בי\"ט", "בין", "תפורין", "בין", "שאינן", "תפורין)", "אבל", "לא", "סנדל", "המסומר", "ולא", "מנעל", "שאינו", "תפור", "(בי\"ט)"]

abbrev send244 (garment sewn spiked : Bool) := garment || (sewn && !spiked)

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["(משלחין", "כלים", "בי\"ט", "בין", "תפורין", "בין", "שאינן", "תפורין)"]) ∧
    (send244 true s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s p : Bool) :
    ((words.drop 8).take 8 = ["אבל", "לא", "סנדל", "המסומר", "ולא", "מנעל", "שאינו", "תפור"]) ∧
    (send244 false s p = true ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.FestivalGiftsAndUnsewnShoes
