import VerifiedTalmud.Catalog

namespace Talmud.NeedlePearl
open Catalog

/- SOURCE: Kiddushin 26b:1–2.
MODELING: Hold the needle and patch fixed. Suppose a pearl worth a thousand zuz can be suspended without expanding the footprint. Treat value as additive. -/

def possible (p : Person) (needle total : Nat) := p=«rav-ashi» ∧ total=needle+1000

theorem refute (n t cap : Nat) (h : possible «rav-ashi» n t) (k : cap<1000) : t>cap := by
  unfold possible at *
  grind

theorem bound (n t cap : Nat) (h : possible «rav-ashi» n t) : t≤cap ↔ 1000≤cap ∧ n≤cap-1000 := by
  unfold possible at *
  grind

end Talmud.NeedlePearl
