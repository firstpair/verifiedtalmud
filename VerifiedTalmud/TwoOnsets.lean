import VerifiedTalmud.Catalog

namespace Talmud.TwoOnsets
open Catalog

/- SOURCE: Sanhedrin 91b:6–7.
MODELING: In the dialogue the initial answers of Rabbi place both onsets at formation. Antoninus moves the soul earlier and the inclination later. Model ordered stages, not biological assertions or an identification with a specific emperor. -/

def soul (p : Person) (f n : Nat) := if p=«antoninus1» then True else f≤n
def impulse (p : Person) (f b n : Nat) := if p=«antoninus1» then b≤n else f≤n

theorem window (f b n : Nat) : (soul «antoninus1» f n ∧ ¬impulse «antoninus1» f b n ∧ (soul rabi f n ↔ impulse rabi f b n)) ↔ n<b := by
  have h : rabi ≠ «antoninus1» := by decide
  simp [soul,impulse,h]

theorem which (f b n : Nat) (h : n<b) : (soul «antoninus1» f n ∧ ¬soul rabi f n) ↔ ¬(impulse rabi f b n ∧ ¬impulse «antoninus1» f b n) := by
  have x : rabi ≠ «antoninus1» := by decide
  simp [soul,impulse,x] <;> omega

end Talmud.TwoOnsets
