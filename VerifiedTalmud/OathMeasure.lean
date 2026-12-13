import VerifiedTalmud.Catalog

namespace Talmud.OathMeasure
open Catalog

/- SOURCE: Shevuot 24a:2.
MODELING: Record the quantity distinction cited to explain Reish Lakish. The first flag marks any positive amount, the offering threshold is one olive in arbitrary positive units. -/

def belowOffering (p : Person) (x : Nat) (olive : Nat) := p=«shimon-bar-yochai» ∧ (0<x ∧ x<olive)

theorem criterion (x : Nat) (olive : Nat) (h : belowOffering «shimon-bar-yochai» x olive) (y : Nat) (_k : belowOffering «shimon-bar-yochai» y olive) : olive≤x+y ↔ olive-x≤y := by
  unfold belowOffering at *
  grind

theorem consequence (olive : Nat) : (∃ n, belowOffering «shimon-bar-yochai» n olive) ↔ 2≤olive := by
  unfold belowOffering; constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨1,rfl,by omega,by omega⟩

end Talmud.OathMeasure
