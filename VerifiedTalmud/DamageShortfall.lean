import VerifiedTalmud.Catalog

namespace Talmud.DamageShortfall
open Catalog

/- SOURCE: Bava Kamma 13a:18–23.
MODELING: Natan’s shortfall rule only where the second party bears residual responsibility, as in the pit illustration. No extension to a single body or determination of shares. -/

def residual (p : Person) (share paid : Nat) := if p=«rabbi-natan-habavli» then share-paid else 0

theorem total (s p : Nat) (h : p≤s) : p+residual «rabbi-natan-habavli» s p=s := by
  simp [residual]; omega

theorem offset (s p d : Nat) (h : p+d≤s) : residual «rabbi-natan-habavli» s (p+d)+d=residual «rabbi-natan-habavli» s p := by
  simp [residual]; omega

end Talmud.DamageShortfall
