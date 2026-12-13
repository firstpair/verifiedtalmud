import VerifiedTalmud.Catalog

namespace Talmud.RelativeLineage
open Catalog

/- SOURCE: Kiddushin 71a:4.
MODELING: Use ordinal ranks only to test the comparative language of the transmitted tradition. No empirical ranking of communities is asserted. -/

def ranking (p : Person) (other : Nat) (land : Nat) (babylon : Nat) := p=«rabbi-yishmael-b-yose» ∧ other<land ∧ land<babylon

theorem transitiveConsequence (other : Nat) (land : Nat) (babylon : Nat) : ranking «rabbi-yishmael-b-yose» other land babylon → other+2≤babylon := by
  unfold ranking at *
  grind

theorem minimumSpacing (other : Nat) (land : Nat) (babylon : Nat) : ranking «rabbi-yishmael-b-yose» other land babylon → babylon=other+2 → land=other+1 ∧ babylon=land+1 := by
  unfold ranking at *
  grind

end Talmud.RelativeLineage
