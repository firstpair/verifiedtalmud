import VerifiedTalmud.Catalog
/-! Sotah 13a:7–11. SOURCE: Rebecca's two sons die on different days,
but are buried on one day. MODEL: natural-number dates with nonnegative
delays. No duration or historical date is assumed. -/
namespace Talmud.BurialDay
open Catalog

def sons (mother p : Person) := mother = «rebecca» ∧ (p = «jacob» ∨ p = «esau»)
def reading (d b : Person → Nat) := d «jacob» ≠ d «esau» ∧ b «jacob» = b «esau»

theorem common (d b : Person → Nat) (h : reading d b) (p q : Person)
    (hp : sons «rebecca» p) (hq : sons «rebecca» q) : b p = b q := by
  rcases hp.2 with rfl|rfl <;> rcases hq.2 with rfl|rfl
  · rfl
  · exact h.2
  · exact h.2.symm
  · rfl

theorem unequalWait (d w : Person → Nat) (h : reading d (fun p => d p + w p)) :
    w «jacob» ≠ w «esau» := by
  obtain ⟨a,b⟩ := h
  dsimp only at b
  omega

theorem order (d w : Person → Nat) (h : reading d (fun p => d p + w p)) :
    d «jacob» < d «esau» ↔ w «esau» < w «jacob» := by
  have a := h.2
  dsimp only at a
  omega

theorem exampleDays : ∃ d b : Person → Nat, reading d b ∧ (∀ p, d p ≤ b p) := by
  refine ⟨fun p => if p = «jacob» then 0 else 1, fun _ => 1, ?_, ?_⟩
  · unfold reading
    decide
  · intro p
    dsimp only
    split <;> decide

end Talmud.BurialDay
