import VerifiedTalmud.Catalog
/-! 47b:4. Disputed boundary day left open. Only the disqualified son of a priest in this report. -/
namespace Talmud.PriestlyRedemption
open Catalog

def obligation (p : Person) (days : Nat) (self : Prop) :=
  p = «rebbi-simeon-b-yosina» ∧ (days < 30 → self) ∧ (30 < days → ¬ self)

theorem divergence (d : Nat) : obligation «rebbi-simeon-b-yosina» d True ∧ obligation «rebbi-simeon-b-yosina» d False ↔ d = 30 := by
  simp [obligation]
  omega

theorem succession (a b : Nat) (s : Prop) (h : a < 30) (k : 30 < b) :
    ¬ (obligation «rebbi-simeon-b-yosina» a s ∧ obligation «rebbi-simeon-b-yosina» b s) := fun x => x.2.2.2 k (x.1.2.1 h)

end Talmud.PriestlyRedemption
