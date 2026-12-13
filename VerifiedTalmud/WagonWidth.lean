import VerifiedTalmud.Catalog

namespace Talmud.WagonWidth
open Catalog

/- SOURCE: Shabbat 99a:3–5.
MODELING: Use half-cubit ticks. The between-wagon gap in Abaye’s account is five cubits. In the fifteen-cubit reconstruction use two wagons of Rava’s width and two equal lateral allowances. The remaining strip is for the attendant. -/

def measure (p : Person) := if p=abaye then 10 else if p=rava then 5 else 0
def span (gap width extra : Nat) := gap+4*width+extra

theorem strip (n : Nat) : span (measure abaye) (measure rava) n = 32 ↔ n=2 := by
  have h : rava ≠ abaye := by decide
  simp [span,measure,h]; omega

theorem notWidth (w : Nat) : span (measure abaye) w 0 ≠ 32 := by
  simp [span,measure]; omega

end Talmud.WagonWidth
