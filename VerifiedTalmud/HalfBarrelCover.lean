import VerifiedTalmud.Catalog

namespace Talmud.HalfBarrelCover
open Catalog

/- SOURCE: Shabbat 139b:16.
MODELING: Rav distinguishes half from full coverage. Model only the stated fractions for positive whole-unit capacity. -/

def allowed (p : Person) (covered : Nat) (total : Nat) := p=rav ∧ 0<total ∧ 2*covered=total

def barred (p : Person) (covered : Nat) (total : Nat) := p=rav ∧ covered=total

theorem remainingArea (covered : Nat) (total : Nat) : allowed rav covered total → total-covered=covered ∧ 0<covered := by
  unfold allowed at *
  grind

theorem reachFullCoverage (covered : Nat) (total : Nat) (more : Nat) : allowed rav covered total → (barred rav (covered+more) total ↔ more=covered) := by
  unfold allowed barred at *
  grind

end Talmud.HalfBarrelCover
