import VerifiedTalmud.Catalog
/-! 126b:11–12. The first flag says the space is needed for guests (or for the study hall), the second that the baskets form a storehouse. One may clear baskets for guests but not empty a storehouse. The first flag says the item is fit for some consumer, the second that it is untithed. Dry lupine is food for goats, so it may be moved; untithed produce may not. -/
namespace Talmud.BasketsForGuestsNotTheStorehouse
open Catalog

def paragraph11 : List String := ["מתני׳", "מפנין", "אפילו", "ארבע", "וחמש", "קופות", "של", "תבן", "ושל", "תבואה", "מפני", "האורחים", "ומפני", "בטול", "בהמ\"ד", "אבל", "לא", "את", "האוצר"]
def paragraph12 : List String := ["מפנין", "תרומה", "טהורה", "ודמאי", "ומעשר", "ראשון", "שניטלה", "תרומתו", "ומעשר", "שני", "והקדש", "שנפדו", "והתורמוס", "היבש", "מפני", "שהוא", "מאכל", "לעזים"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayMove (forGuests storehouse : Bool) : Bool := forGuests && !storehouse
abbrev movable (fitForSomeone untithed : Bool) : Bool := fitForSomeone && !untithed

theorem textualCase (s : Bool) :
    ((words.drop 15).take 4 = ["אבל", "לא", "את", "האוצר"]) ∧
    (mayMove true s = !s ∧ mayMove false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 31).take 6 = ["והתורמוס", "היבש", "מפני", "שהוא", "מאכל", "לעזים"]) ∧
    (movable true false = true ∧ movable f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BasketsForGuestsNotTheStorehouse
