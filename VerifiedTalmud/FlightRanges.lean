import VerifiedTalmud.Catalog

namespace Talmud.FlightRanges
open Catalog
set_option autoImplicit false

def beyond (p : Person) (unit distance : Nat) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ 50 < distance ∧ distance ≤ 4*unit

theorem witness (m : Nat) : (∃ d, beyond «rebbi-yose-b-rebbu-abun» m d) ↔ 51 ≤ 4*m := by
  constructor
  · rintro ⟨d, _, x, y⟩
    omega
  · intro h
    exact ⟨51,rfl,by decide,h⟩

theorem margin (m d : Nat) (a : beyond «rebbi-yose-b-rebbu-abun» m d) : d - 50 + (4*m - d) = 4*m - 50 := by
  unfold beyond at *
  grind

end Talmud.FlightRanges
