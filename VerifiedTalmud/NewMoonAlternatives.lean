import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:10:1–2.
MODEL: On two adjacent days index the possible New Moon by absolute
day numbers. Test Dosa's alternatives for referential consistency,
independently of the Sages' disagreement over the wording or mention.
-/

namespace Talmud.NewMoonAlternatives
open Catalog

def formula (teacher : Person) (first : Bool) (now event : Nat) : Prop :=
  teacher = «rabbi-dosa-b-harkinas» ∧
  (event = now ∨ (if first then event = now+1 else event+1 = now))

theorem stable (d e : Nat) :
    formula «rabbi-dosa-b-harkinas» true d e ↔
    formula «rabbi-dosa-b-harkinas» false (d+1) e := by
  simp [formula]
  omega

theorem adjacentNecessary (d k : Nat) :
    (∀ e, formula «rabbi-dosa-b-harkinas» true d e ↔
      formula «rabbi-dosa-b-harkinas» false k e) ↔ k = d+1 := by
  constructor
  · intro h
    have a := h (d+1)
    have b := h d
    simp [formula] at a b
    omega
  · rintro rfl
    exact stable d

theorem repetition (d e : Nat) :
    (formula «rabbi-dosa-b-harkinas» true d e ∧
     formula «rabbi-dosa-b-harkinas» true (d+1) e) ↔ e = d+1 := by
  simp [formula]
  omega

theorem ambiguityRemains (d : Nat) :
    ∃ e f, e ≠ f ∧ formula «rabbi-dosa-b-harkinas» true d e ∧
      formula «rabbi-dosa-b-harkinas» false (d+1) e ∧
      formula «rabbi-dosa-b-harkinas» true d f ∧
      formula «rabbi-dosa-b-harkinas» false (d+1) f := by
  refine ⟨d,d+1,?_⟩
  simp [formula]

/-- One possible objection is to the conditional wording alone.
    Another says the mention is unnecessary. Neither asserts a ban. -/
def obligation (reporter : Person) (wordingOnly mention : Bool) : Prop :=
  reporter = «rabbi-yaakov-b-acha» ∧ (wordingOnly = true → mention = true)

theorem distinguishingConduct (m : Bool) :
    (obligation «rabbi-yaakov-b-acha» false m ∧
    ¬ obligation «rabbi-yaakov-b-acha» true m) ↔ m = false := by
  cases m <;> simp [obligation]

end Talmud.NewMoonAlternatives
