import VerifiedTalmud.Catalog

namespace Talmud.TabletReversal
open Catalog

/- SOURCE: Shabbat 104a:3.
MODELING: Ḥisda describes reversed letter order on the two faces. Model positions from zero for a finite line with no glyph transformations. -/

def tabletReversal (p : Person) (length : Nat) (front : Nat) (back : Nat) := p=«rav-chisda» ∧ (front+back+1=length)

theorem criterion (length : Nat) (front : Nat) (back : Nat) (h : tabletReversal «rav-chisda» length front back) : front<length ∧ back<length := by
  unfold tabletReversal at *
  grind

theorem consequence (length : Nat) (front : Nat) (back : Nat) (other : Nat) (h : tabletReversal «rav-chisda» length front back) (j : tabletReversal «rav-chisda» length front other) : back=other := by
  unfold tabletReversal at *
  grind

end Talmud.TabletReversal
