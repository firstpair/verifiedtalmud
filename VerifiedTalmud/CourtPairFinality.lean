import VerifiedTalmud.Catalog

namespace Talmud.CourtPairFinality
open Catalog
set_option autoImplicit false

def panel (p : Person) (n : Nat) (c r : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ((c ∧ n=2 ∧ ¬r) ∨ (¬c ∧ n=3) ∨ (¬c ∧ n=2 ∧ r))

theorem distinction (n : Nat) (c r : Prop) (h : panel «rabban-shimon-b-gamliel-(ii)» n c r) (k : n=2) : (c ↔ ¬r) := by
  unfold panel at *
  grind

theorem finality (n : Nat) (c r : Prop) (h : panel «rabban-shimon-b-gamliel-(ii)» n c r) (k : ¬r) : (¬c ↔ n=3) ∧ (c ↔ n<3) := by
  unfold panel at *
  grind

end Talmud.CourtPairFinality
