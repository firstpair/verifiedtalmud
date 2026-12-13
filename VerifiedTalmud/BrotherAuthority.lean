import VerifiedTalmud.Catalog

namespace Talmud.BrotherAuthority
open Catalog
set_option autoImplicit false

def power (p : Person) (brothers : Nat) :=
  0 < brothers ∧ (p = «rabbi-eliezer-b-hyrcanus» ∨ (p = «rabbi-yehoshua-b-hananyah» ∧ brothers = 1))

theorem divergence (n : Nat) :
    power «rabbi-eliezer-b-hyrcanus» n ∧ ¬power «rabbi-yehoshua-b-hananyah» n ↔ 2 ≤ n := by
  simp [power,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  omega

theorem second (n : Nat) :
    power «rabbi-yehoshua-b-hananyah» n ∧ ¬power «rabbi-akiva» n ↔ n = 1 := by
  simp [power,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide,show «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» by decide,show «rabbi-akiva» ≠ «rabbi-yehoshua-b-hananyah» by decide]
  omega

end Talmud.BrotherAuthority
