import VerifiedTalmud.Catalog
/-! 39b:1–3. Compare the end of the blessing and the instant of breaking. Separately compare the preferred items in the two bread cases. No inference about validity from preference. -/
namespace Talmud.BreadAndBlessing
open Catalog

def timing (who : Person) (endTime breaking : Nat) :=
  (who = «rabbi-chiyya» ∧ endTime = breaking) ∨ (who = «rava» ∧ endTime < breaking)

theorem distinct (e b : Nat) :
    ¬ (timing «rabbi-chiyya» e b ∧ timing «rava» e b) := by
  have d : «rabbi-chiyya» ≠ «rava» := by decide
  simp [timing,d,Ne.symm d]
  omega

def chooseSlice (who : Person) (wheatAgainstBarley : Prop) :=
  who = «rav-huna» ∨ (who = «rabbi-yochanan-b-napacha» ∧ wheatAgainstBarley)

theorem convergence (w : Prop) : (chooseSlice «rav-huna» w ↔ chooseSlice «rabbi-yochanan-b-napacha» w) ↔ w := by
  simp [chooseSlice,show «rabbi-yochanan-b-napacha» ≠ «rav-huna» by decide]

theorem order (e b : Nat) :
    (timing «rabbi-chiyya» e b ∨ timing «rava» e b) ↔ e ≤ b := by
  have d : «rabbi-chiyya» ≠ «rava» := by decide
  simp [timing,d,Ne.symm d]
  omega

end Talmud.BreadAndBlessing
