import VerifiedTalmud.Catalog

namespace Talmud.RestAcrossNightfall
open Catalog

/- SOURCE: Sanhedrin 87b:7–8.
MODELING: Assume the stated prior labor and birth. Use equal-duration cycles, with delay until the next night boundary zero when already there. Count uninterrupted relief from pain. -/

def elapsed (p : Person) (rest : Nat) (cycle : Nat) := p=Person.eliezer ∧ cycle≤rest

def aligned (p : Person) (delay : Nat) (rest : Nat) (cycle : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ delay+cycle≤rest

theorem separationInterval (delay : Nat) (rest : Nat) (cycle : Nat) : elapsed Person.eliezer rest cycle ∧ ¬aligned «rabbi-yehoshua-b-hananyah» delay rest cycle ↔ cycle≤rest ∧ rest<delay+cycle := by
  unfold elapsed aligned at *
  grind

theorem leastExtension (delay : Nat) (rest : Nat) (cycle : Nat) : elapsed Person.eliezer rest cycle → aligned «rabbi-yehoshua-b-hananyah» delay (rest+delay) cycle ∧ ∀ n, aligned «rabbi-yehoshua-b-hananyah» delay (cycle+n) cycle → delay≤n := by
  unfold elapsed aligned at *
  grind

end Talmud.RestAcrossNightfall
