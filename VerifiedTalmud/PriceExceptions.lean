import VerifiedTalmud.Catalog

namespace Talmud.PriceExceptions
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 4:6:1–2.
MODELING: Use only the price-discrepancy exemption. Distinguish sacrificial property with responsibility, the proposed additions for ordinary sales, and the answer to the proposed pairing rationale. No additional sanctions are modeled. -/

def sacrificial (p : Person) (responsible : Prop) :=
  p = «shimon-bar-yochai» ∧ responsible
def extra (p : Person) (scroll animal pearl : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (scroll ∨ animal ∨ pearl)

theorem responsibility (r : Prop) :
    (sacrificial «shimon-bar-yochai» r ∧ ¬ sacrificial «shimon-bar-yochai» (¬ r)) ↔ r := by
  simp [sacrificial]

theorem pairing (s a p : Nat → Prop)
    (outside : ∃ i, ¬ s i ∧ ¬ a i ∧ ¬ p i)
    (pair : Nat → Prop) (universal : ∀ i, pair i) :
    ¬ ∀ i, pair i → extra «rabbi-yehudah-b-ilai» (s i) (a i) (p i) := by
  obtain ⟨i,x,y,z⟩ := outside
  intro h
  exact (h i (universal i)).2.elim x (fun k => k.elim y z)

theorem needed (s a p : Nat → Prop) :
    (∀ i, extra «rabbi-yehudah-b-ilai» (s i) (a i) (p i)) ↔
    ¬ ∃ i, ¬ s i ∧ ¬ a i ∧ ¬ p i := by
  simp [extra]
  <;> grind

end Talmud.PriceExceptions
