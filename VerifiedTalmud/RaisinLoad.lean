import VerifiedTalmud.Catalog

namespace Talmud.RaisinLoad
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 8:4:2.
MODELING: Use Gamliel the Twin’s question about the raisin load. Test the correction from national to local production for two hypothetical places using arbitrary units. -/

def localClaim (q : Person) (a b load : Nat) := q=«gamliel-the-twin» ∧ a<load ∧ b<load

theorem pool (a b l : Nat) (h : localClaim «gamliel-the-twin» a b l) : l≤a+b ↔ l-a≤b := by
  unfold localClaim at *
  grind

theorem exampleCase (l : Nat) : (∃ a b, localClaim «gamliel-the-twin» a b l ∧ l≤a+b) ↔ 2≤l := by
  constructor
  · unfold localClaim; grind
  · intro h; exact ⟨1,l-1,by unfold localClaim; grind⟩

end Talmud.RaisinLoad
