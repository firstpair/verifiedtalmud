import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98a:12-13. Rabbi Alexandri transmits paired readings of hastening versus appointed time and clouds versus donkey.
MODEL: Assume the same merit condition in both explanations and strict acceleration for hastening. Model the readings conditionally, without dating events.
-/
namespace Talmud.PairedRedemptionSigns
open Catalog

def test (v : Person) (merit clouds : Prop) (actual appointed : Nat) := v=«rabbi-alexandri» ∧ (clouds ↔ merit) ∧ (merit → actual<appointed) ∧ (¬merit → actual=appointed)

theorem criterion (m c : Prop) (a t : Nat) (h : test «rabbi-alexandri» m c a t) :
    (c ↔ a<t) ∧ (¬c ↔ a=t) := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (a t : Nat) :
    (∃ m : Prop, test «rabbi-alexandri» m c a t) ↔ a≤t ∧ (c ↔ a<t) := by
  constructor
  · rintro ⟨m,h⟩
    simp [test] at h <;> grind
  · intro h
    exact ⟨c,by simp [test] <;> grind⟩

end Talmud.PairedRedemptionSigns
