import VerifiedTalmud.Catalog
/-! 34a:5. The flags indicate membership in the list. The comparison concerns small and excessive measures only. In the social case the measure is the extent of polite refusal. -/
namespace Talmud.ThreeThingsInModeration
open Catalog

def words : List String := ["ת\"ר", "שלשה", "רובן", "קשה", "ומיעוטן", "יפה", "ואלו", "הן", "שאור", "ומלח", "וסרבנות"]

abbrev benefit2045 (leaven salt refusal excess : Bool) := (leaven || salt || refusal) && !excess

theorem textualCase (l s r : Bool) :
    ((words.drop 1).take 5 = ["שלשה", "רובן", "קשה", "ומיעוטן", "יפה"] ∧
     (words.drop 8).take 3 = ["שאור", "ומלח", "וסרבנות"]) ∧
    (benefit2045 l s r false = true ↔ l = true ∨ s = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> cases r <;> decide

theorem consequence (e : Bool) :
    ((words.drop 2).take 9 = ["רובן", "קשה", "ומיעוטן", "יפה", "ואלו", "הן", "שאור", "ומלח", "וסרבנות"]) ∧
    (benefit2045 false false true e ≠ benefit2045 false false false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeThingsInModeration
