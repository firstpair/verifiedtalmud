import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:3:3. Huna's account of a falsely early date in a divorce document.
MODEL: Compare the status inferred from the recorded date with a chronology using the actual date. Fix a convention that a divorce is in force from its date.
-/
namespace Talmud.DateDistortion
open Catalog

def prior (v : Person) (date event : Nat) :=
  v = «rav-huna» ∧ date ≤ event

theorem interval (r a e : Nat) :
    (prior «rav-huna» r e ∧ ¬ prior «rav-huna» a e) ↔ r ≤ e ∧ e < a := by
  simp [prior]

theorem possible (r a : Nat) :
    (∃ e, prior «rav-huna» r e ∧ ¬ prior «rav-huna» a e) ↔ r < a := by
  simp [interval]
  constructor
  · rintro ⟨e,h,q⟩; omega
  · intro h; exact ⟨r, Nat.le_refl _,h⟩

theorem agreement (r a : Nat) :
    (∀ e, prior «rav-huna» r e ↔ prior «rav-huna» a e) ↔ r=a := by
  simp [prior]
  constructor
  · intro h; have p := h r; have q := h a; omega
  · intro h; simp [h]

end Talmud.DateDistortion
