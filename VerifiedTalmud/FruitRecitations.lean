import VerifiedTalmud.Catalog

namespace Talmud.FruitRecitations
open Catalog
set_option autoImplicit false

def count (p : Person) (occasions : Nat) :=
  if p = «rabban-gamliel» ∨ p = «rabbi-akiva» then 3 * occasions else occasions

theorem equality (fruit boiled : Nat) :
    count «rabban-gamliel» fruit = count «rabbi-akiva» boiled ↔ fruit = boiled := by
  simp [count]
  omega

theorem reconstruct (f b short total occasions : Nat)
    (ht : count «rabban-gamliel» f + count «rabbi-akiva» b + short = total)
    (hn : f + b + short = occasions) :
    total - occasions = 2 * (f+b) ∧ short = (3 * occasions - total) / 2 := by
  simp [count] at ht
  omega

end Talmud.FruitRecitations
