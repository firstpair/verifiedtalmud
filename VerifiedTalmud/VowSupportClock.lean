import VerifiedTalmud.Catalog

namespace Talmud.VowSupportClock
open Catalog
set_option autoImplicit false

inductive Waiting where
  | months (n : Nat)
  | days (n : Nat)
def support : Waiting → Prop
  | .months n => 12 ≤ n
  | .days n => 30 ≤ n
def power (p : Person) (w : Waiting) (entered : Prop) :=
  entered ∨ (p = «rabbi-eliezer-b-hyrcanus» ∧ support w)

theorem gap (w : Waiting) (entered : Prop) :
    (power «rabbi-eliezer-b-hyrcanus» w entered ∧ ¬entered) ↔ support w ∧ ¬entered := by
  unfold power
  grind

theorem commonNumber (n : Nat) :
    (power «rabbi-eliezer-b-hyrcanus» (.months n) False ∧ ¬power «rabbi-eliezer-b-hyrcanus» (.days n) False) ↔
    12 ≤ n ∧ n < 30 := by
  simp [power, support]

end Talmud.VowSupportClock
