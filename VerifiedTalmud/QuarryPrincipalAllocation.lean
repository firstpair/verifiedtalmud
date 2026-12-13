import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 79b:9. Meir treats sulfur and alum as principal while the Rabbis call them produce. Salt and sand are produce.
MODEL: Compare produce portions of an extraction total valued additively, ignoring costs.
-/
namespace Talmud.QuarryPrincipalAllocation
open Catalog

def test (v : Person) (sages : Prop) (shore mine income : Nat) := v=«rabbi-meir» ∧ (sages ∧ income=shore+mine ∨ ¬sages ∧ income=shore)

theorem criterion (s m a b : Nat) (_h : test «rabbi-meir» False s m a) (_k : test «rabbi-meir» True s m b) :
    b-a=m ∧ a≤b := by
  simp [test] at * <;> grind

theorem boundary (s m a b : Nat) (_h : test «rabbi-meir» False s m a) (_k : test «rabbi-meir» True s m b) :
    2*a<b ↔ s<m := by
  simp [test] at * <;> grind

end Talmud.QuarryPrincipalAllocation
