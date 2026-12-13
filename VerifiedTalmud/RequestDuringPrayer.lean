import VerifiedTalmud.Catalog

namespace Talmud.RequestDuringPrayer
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:4:9.
MODELING: Model Huna's location in the hearing of prayer as strictly internal to the entire service. Compare taking either anonymous sequence as external. -/

def inside (p : Person) (start : Nat) (request : Nat) (finish : Nat) := p=«rav-huna» ∧ start<request ∧ request<finish

def outside (start : Nat) (request : Nat) (finish : Nat) := request<start ∨ finish<request

theorem excludingBothSequences (start : Nat) (request : Nat) (finish : Nat) : inside «rav-huna» start request finish → ¬outside start request finish ∧ start+2≤finish := by
  unfold inside outside at *
  grind

theorem converseAtDistinctEndpoints (start : Nat) (request : Nat) (finish : Nat) : request≠start → request≠finish → (¬outside start request finish ↔ inside «rav-huna» start request finish) := by
  unfold inside outside at *
  grind

end Talmud.RequestDuringPrayer
