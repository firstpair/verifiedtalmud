import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 4a:14. Rabbi Abbahu contrasts gradual collection from a friend and immediate collection from an enemy.
MODEL: Compare equal debts, representing the friend’s installments by a positive first payment with positive remainder.
-/
namespace Talmud.CreditorParable
open Catalog

def test (v : Person) (debt first : Nat) (friend : Prop) := v=«rabbi-abahu» ∧ 0<first ∧ (friend ∧ first<debt ∨ ¬friend ∧ first=debt)

theorem criterion (d f g : Nat) (h : test «rabbi-abahu» d f True) (k : test «rabbi-abahu» d g False) :
    f<g ∧ g-f=d-f := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    (∃ f, test «rabbi-abahu» d f True) ↔ 2≤d := by
  constructor
  · rintro ⟨f,h⟩
    simp [test] at h <;> omega
  · intro k
    exact ⟨1,by simp [test] <;> omega⟩

end Talmud.CreditorParable
