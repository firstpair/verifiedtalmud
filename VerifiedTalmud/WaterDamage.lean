import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 48b:2-4. Rava’s statement about contaminated water is revised from timing to direct versus indirect cause.
MODEL: Compare the proposed and revised reports counterfactually, without asserting that every combination occurred.
-/
namespace Talmud.WaterDamage
open Catalog

def test (v : Person) (revised immediate direct : Prop) := v=«rava» ∧ ((revised ∧ direct) ∨ (¬revised ∧ immediate))

theorem distinction (i d : Prop) :
    (test «rava» True i d ↔ test «rava» False i d) ↔ (i ↔ d) := by
  simp [test] at * <;> grind

theorem robust (i d : Prop) :
    (∀ r, test «rava» r i d) ↔ i ∧ d := by
  constructor
  · intro h; have p:=h True; have q:=h False; simp [test] at p q; exact ⟨q,p⟩
  · intro h r; simp [test,h.1,h.2]; grind

end Talmud.WaterDamage
