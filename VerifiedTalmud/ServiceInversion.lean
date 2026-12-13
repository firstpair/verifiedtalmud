import VerifiedTalmud.Catalog

namespace Talmud.ServiceInversion
open Catalog

/- SOURCE: Sanhedrin 49b:6.
MODELING: Pappa cites the required order for the specified Yom Kippur acts. Model strict precedence for successive pairs only. -/

def serviceInversion (p : Person) (a : Nat) (b : Nat) := p=«rav-pappa» ∧ (a<b)

theorem criterion (a : Nat) (b : Nat) (c : Nat) (h : serviceInversion «rav-pappa» a b) (k : serviceInversion «rav-pappa» b c) : a+2≤c := by
  unfold serviceInversion at *
  grind

theorem consequence (a : Nat) (b : Nat) (h : serviceInversion «rav-pappa» a b) (d : Nat) : b-d<a ↔ 0<a ∧ b-a<d := by
  unfold serviceInversion at *
  grind

end Talmud.ServiceInversion
