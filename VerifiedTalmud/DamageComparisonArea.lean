import VerifiedTalmud.Catalog

namespace Talmud.DamageComparisonArea
open Catalog

/- SOURCE: Bava Kamma 58b:11–14.
MODELING: Use the concluding sixtyfold comparison rather than Rav Pappa's rejected reading. Count the damaged plot inside the comparison area in common units. -/

def ratio (damage : Nat) (area : Nat) (remaining : Nat) := area=60*damage ∧ area=damage+remaining

theorem intactPortion (damage : Nat) (area : Nat) (remaining : Nat) : ratio damage area remaining → remaining=59*damage := by
  unfold ratio at *
  grind

theorem impossibilityOfIsolation (damage : Nat) (area remaining d a : Nat) : ratio damage area remaining → ratio d a remaining → 0<damage → damage<area ∧ damage=d ∧ area=a := by
  unfold ratio at *
  grind

end Talmud.DamageComparisonArea
