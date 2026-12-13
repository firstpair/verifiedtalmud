import VerifiedTalmud.Catalog

namespace Talmud.BasinOvernight
open Catalog

/- SOURCE: Zevachim 21a:8–9.
MODELING: Ilfa’s report through Yohanan and Asi distinguishes night service from the next day for the basin not submerged by evening. Count required uses over the two periods. -/

def basinOvernight (p : Person) (night : Nat) (day : Nat) (valid : Nat) (invalid : Nat) := p=«ilfa» ∧ (valid=night ∧ invalid=day)

theorem criterion (night : Nat) (day : Nat) (valid : Nat) (invalid : Nat) (h : basinOvernight «ilfa» night day valid invalid) : valid+invalid=night+day := by
  unfold basinOvernight at *
  grind

theorem consequence (night : Nat) (day : Nat) (valid : Nat) (invalid : Nat) (h : basinOvernight «ilfa» night day valid invalid) : 0<(valid+invalid)-day ↔ 0<night := by
  unfold basinOvernight at *
  grind

end Talmud.BasinOvernight
