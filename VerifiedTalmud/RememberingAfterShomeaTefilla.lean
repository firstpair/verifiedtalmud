import VerifiedTalmud.Catalog
/-! 29b:1. Use the aligned rain request case. Index the last available moment in the blessing inclusively. Consider the return rule in the aligned explanation only after the last opportunity has passed. -/
namespace Talmud.RememberingAfterShomeaTefilla
open Catalog

def words : List String := ["הא", "דאדכר", "בתר", "שומע", "תפלה:"]

abbrev late (lastChance rememberedAt : Nat) := lastChance < rememberedAt

theorem textualCase (b r : Nat) :
    ((words.drop 0).take 5 = ["הא", "דאדכר", "בתר", "שומע", "תפלה:"]) ∧
    (late b r ↔ b+1 ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold late; omega

theorem consequence (b r d : Nat) :
    ((words.drop 2).take 3 = ["בתר", "שומע", "תפלה:"]) ∧
    (r ≤ b → (late b (r+d) ↔ b-r < d)) := by
  refine ⟨by decide, ?_⟩
  unfold late; omega

end Talmud.RememberingAfterShomeaTefilla
