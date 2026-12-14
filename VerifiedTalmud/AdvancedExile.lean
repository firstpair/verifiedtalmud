import VerifiedTalmud.Catalog

namespace Talmud.AdvancedExile
open Catalog

/- SOURCE: Sanhedrin 38a:6–7.
MODELING: Treat the written threshold and the advanced exile as distinct in this homiletic chronology. Use the 852 reading as the threshold rather than an absolute historical date. -/

def chronology (a b : Person) (t y : Nat) := a=«ulla» ∧ b=«rav-aha-b-yaakov» ∧ y+2=t ∧ t=852

theorem derivedInterval (target : Nat) (actual : Nat) (start : Nat) : chronology «ulla» «rav-aha-b-yaakov» target actual → start+actual=start+850 ∧ start+actual<start+target := by
  unfold chronology at *
  grind

theorem remainingWindow (target : Nat) (actual : Nat) : chronology «ulla» «rav-aha-b-yaakov» target actual → ∀ n : Nat, (actual<n ∧ n<target ↔ n=851) := by
  unfold chronology at *
  grind

end Talmud.AdvancedExile
