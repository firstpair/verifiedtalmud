import VerifiedTalmud.Catalog
/-! Sanhedrin 107a:6,9. MODEL of the school of R. Ishmael’s
unripe fruit metaphor. Eventual suitability and timing are separate predicates.
Natural numbers order stages, not historical dates. -/
namespace Talmud.EarlyFruit
open Catalog

def intended (a b : Person) := a = «king-david» ∧ b = «batsheva3»
def timely (a b : Person) (t ripe : Nat) := intended a b ∧ ripe ≤ t
def reported (p q : Person) := p = «batsheva3» ∧ q = «uriah-the-hittite»
theorem delay (t ripe d : Nat) :
    timely «king-david» «batsheva3» (t+d) ripe ∧ ¬timely «king-david» «batsheva3» t ripe ↔ t < ripe ∧ ripe - t ≤ d := by
  simp [timely,intended]
  omega
theorem tooEarly (t ripe : Nat) (h : t < ripe) :
    intended «king-david» «batsheva3» ∧ ¬timely «king-david» «batsheva3» t ripe := by simp [timely,intended, Nat.not_le.mpr h]
theorem separate (p : Person) :
    reported «batsheva3» p → ∀ t r, ¬timely p «batsheva3» t r := by
  rintro ⟨_,rfl⟩
  simp [timely, intended, show «uriah-the-hittite» ≠ «king-david» by decide]

end Talmud.EarlyFruit
