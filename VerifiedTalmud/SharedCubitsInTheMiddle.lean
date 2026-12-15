import VerifiedTalmud.Catalog
/-! 45a:27. Index whole cubit cells along one axis. Take the earlier start first and omit the upper endpoint. Assume the same ordered starts. Model the permitted middle as the intersection of the two stretches. -/
namespace Talmud.SharedCubitsInTheMiddle
open Catalog

def words : List String := ["היו", "שנים", "מקצת", "אמותיו", "של", "זה", "בתוך", "אמותיו", "של", "זה", "מביאין", "ואוכלין", "באמצע"]

abbrev within (start x : Nat) := start ≤ x ∧ x < start+4
abbrev shared (a b x : Nat) := within a x ∧ within b x

theorem textualCase (a b : Nat) :
    ((words.drop 2).take 8 = ["מקצת", "אמותיו", "של", "זה", "בתוך", "אמותיו", "של", "זה"]) ∧
    (a ≤ b → ((∃ x, shared a b x) ↔ b < a+4)) := by
  refine ⟨by decide, ?_⟩
  intro h; constructor
  · rintro ⟨x,hx⟩; unfold shared within at hx; omega
  · intro hb; exact ⟨b, ⟨h, hb⟩, ⟨Nat.le_refl _, by omega⟩⟩

theorem consequence (a b x : Nat) :
    ((words.drop 10).take 3 = ["מביאין", "ואוכלין", "באמצע"]) ∧
    (a ≤ b → (shared a b x ↔ b ≤ x ∧ x < a+4)) := by
  refine ⟨by decide, ?_⟩
  unfold shared within; omega

end Talmud.SharedCubitsInTheMiddle
