import VerifiedTalmud.Catalog

namespace Talmud.ConsecratedTreeDensity
open Catalog

/- SOURCE: Arakhin 14a:11–12.
MODELING: Three particular trees are at issue. Measure overall planting density in trees per whole beit sea. Area is positive. Test only the case of ten per unit and simultaneous dedication. -/

def includesLand (trees : Nat) (area : Nat) (together : Prop) := together ∧ trees=10*area

theorem intervalExclusion (trees : Nat) (area : Nat) (together : Prop) : together → (¬includesLand trees area together ↔ trees<10*area ∨ trees>10*area) := by
  unfold includesLand at *
  grind

theorem preservingDensity (trees : Nat) (area : Nat) (together : Prop) : includesLand trees area together → ∀ n d : Nat, includesLand (trees+n) (area+d) together ↔ n=10*d := by
  unfold includesLand at *
  grind

end Talmud.ConsecratedTreeDensity
