import VerifiedTalmud.Catalog

namespace Talmud.FifthSeventhEndpoints
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:4:5.
MODELING: Yose bar Abun compares the most distant endpoints of the fifth and seventh hours with the nearest ones. Use positive common hour length and a hypothetical maximum separation for confusion. -/

def near (p : Person) (hour : Nat) (tolerance : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ hour≤tolerance

def far (hour : Nat) (tolerance : Nat) := 3*hour≤tolerance

theorem separatingTolerances (hour : Nat) (tolerance : Nat) : ¬(near «rebbi-yose-b-rebbu-abun» hour tolerance ↔ far hour tolerance) ↔ hour≤tolerance ∧ tolerance<3*hour := by
  unfold near far at *
  grind

theorem aCommonInteriorExample (hour : Nat) : 0<hour → near «rebbi-yose-b-rebbu-abun» hour (2*hour) ∧ ¬far hour (2*hour) := by
  unfold near far at *
  grind

end Talmud.FifthSeventhEndpoints
