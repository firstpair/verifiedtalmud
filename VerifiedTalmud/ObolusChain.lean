import VerifiedTalmud.Catalog

namespace Talmud.ObolusChain
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:1:25.
MODELING: Compare Hanina’s constant six with Mana’s six or eight for each issar. Sum independently across coins. Leave both names unlinked to particular generations. -/

def schedule (sixIssues : Nat) (eightIssues : Nat) (total : Nat) (coins : Nat) := coins=sixIssues+eightIssues ∧ total=6*sixIssues+8*eightIssues

theorem excess (sixIssues : Nat) (eightIssues : Nat) (total : Nat) (coins : Nat) : schedule sixIssues eightIssues total coins → total=6*coins+2*eightIssues := by
  unfold schedule at *
  grind

theorem indistinguishableRates (sixIssues : Nat) (eightIssues : Nat) (total : Nat) (coins : Nat) : schedule sixIssues eightIssues total coins → (total=6*coins ↔ sixIssues=coins) := by
  unfold schedule at *
  grind

end Talmud.ObolusChain
