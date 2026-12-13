import VerifiedTalmud.Catalog

namespace Talmud.PrescribedRite
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:10:4.
MODELING: Count only the two heads at issue for prescribed worship here. Zeira’s exemption contrasted with Ila’s double assessment, without extending to other categories. -/

def doubleCount (p : Person) (ordinary : Nat) (disputed : Nat) (total : Nat) := p=«rabbi-ila-jerusalem» ∧ ordinary≤1 ∧ disputed≤1 ∧ total=ordinary+disputed ∧ total=2

theorem bothHeads (ordinary : Nat) (disputed : Nat) (total : Nat) : doubleCount «rabbi-ila-jerusalem» ordinary disputed total → ordinary=1 ∧ disputed=1 := by
  unfold doubleCount at *
  grind

theorem exemptionIncompatible (ordinary : Nat) (disputed : Nat) (total : Nat) : doubleCount «rabbi-ila-jerusalem» ordinary disputed total → (ordinary+0<total ∧ 0+disputed<total) := by
  unfold doubleCount at *
  grind

end Talmud.PrescribedRite
