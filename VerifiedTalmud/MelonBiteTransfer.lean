import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 2:4:2. A tiny bite suffices to acquire the melon. Rabbi Jonah asks whether the pomegranate follows.
MODEL: Parameterize the open question. Under a restrictive alternative a partial bite is insufficient. Assume complete taking independently suffices.
-/
namespace Talmud.MelonBiteTransfer
open Catalog

def test (v : Person) (extendRule pomegranate : Prop) (taken total : Nat) := v=«rabbi-yonah» ∧ 0<taken ∧ taken≤total ∧ (extendRule ∨ ¬pomegranate ∨ taken=total)

theorem criterion (p : Prop) (a t : Nat) :
    test «rabbi-yonah» True p a t ∧ ¬test «rabbi-yonah» False p a t ↔ p ∧ 0<a ∧ a<t := by
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    (∃ a, test «rabbi-yonah» True True a t ∧ ¬test «rabbi-yonah» False True a t) ↔ 2≤t := by
  constructor
  · rintro ⟨a,h,k⟩
    simp [test] at * <;> omega
  · intro h
    exact ⟨1,by simp [test] <;> omega,by simp [test] <;> omega⟩

end Talmud.MelonBiteTransfer
