import VerifiedTalmud.Catalog

namespace Talmud.TemporarySpice
open Catalog

/- SOURCE: Beitzah 39a:1.
MODELING: Test Ashi’s reason alone against a hypothetical numerical rule at one thousand. No positive nullification rule is inferred when the reason is absent. -/

def blocked (p : Person) (temporary : Prop) (parts : Nat) := p=«rav-ashi» ∧ temporary ∧ parts>0

theorem add (t : Prop) (n k : Nat) (h : blocked «rav-ashi» t n) : blocked «rav-ashi» t (n+k) := by
  unfold blocked at *
  grind

theorem threshold (t : Prop) (n : Nat) (h : n≥1000) : blocked «rav-ashi» t n ↔ t := by
  unfold blocked at *
  grind

end Talmud.TemporarySpice
