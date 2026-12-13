import VerifiedTalmud.Catalog

namespace Talmud.SotahOrderExPost
open Catalog

/- SOURCE: Sotah 19b:7–9.
MODELING: Compare only the textual order of the two rites and Shimon's distinction between ideal order and retrospective validity. Assume distinct times. -/

def usual (offering : Nat) (drinking : Nat) := drinking<offering

def ideal (p : Person) (offering : Nat) (drinking : Nat) := p=«shimon-bar-yochai» ∧ offering<drinking

def accepted (p : Person) (offering : Nat) (drinking : Nat) := p=«shimon-bar-yochai» ∧ (offering<drinking ∨ drinking<offering)

theorem practicalCompatibility (offering : Nat) (drinking : Nat) : accepted «shimon-bar-yochai» offering drinking ∧ ¬ideal «shimon-bar-yochai» offering drinking ↔ usual offering drinking := by
  unfold usual ideal accepted at *
  grind

theorem orderUnderDelay (offering : Nat) (drinking : Nat) : ideal «shimon-bar-yochai» offering drinking → ∀ n, drinking<offering+n → accepted «shimon-bar-yochai» (offering+n) drinking ∧ ¬ideal «shimon-bar-yochai» (offering+n) drinking := by
  unfold ideal accepted at *
  grind

end Talmud.SotahOrderExPost
