import VerifiedTalmud.Catalog

namespace Talmud.SaltFraction
open Catalog

/- SOURCE: Shabbat 108b:6.
MODELING: Use common additive measures and read Abaye’s proportions as an exact ratio. Do not extrapolate a physical flotation law or a practical ruling. -/

def ratio (p : Person) (salt water : Nat) := p=abaye ∧ 0<water ∧ salt=2*water

theorem recover (s w : Nat) (h : ratio abaye s w) : (s+w)/3=w ∧ (s+w)%3=0 ∧ 2*((s+w)/3)=s := by
  unfold ratio at *
  grind

theorem extend (s w a b : Nat) (h : ratio abaye s w) : ratio abaye (s+a) (w+b) ↔ a=2*b := by
  unfold ratio at *
  grind

end Talmud.SaltFraction
