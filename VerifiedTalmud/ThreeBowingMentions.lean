import VerifiedTalmud.Catalog

namespace Talmud.ThreeBowingMentions
open Catalog

/- SOURCE: Sanhedrin 63a:5–7.
MODELING: Compare the first and revised allocations of the three references in Abaye's statement. The corrected reading treats both related and wholly unfamiliar modes as nonstandard, with exact customary use otherwise covered. -/

def budget (p : Person) (customary : Nat) (nonstandard : Nat) (division : Nat) (total : Nat) := p=abaye ∧ total=3 ∧ customary+nonstandard+division=total ∧ division=1

theorem allocationTradeoff (customary : Nat) (nonstandard : Nat) (division : Nat) (total : Nat) : budget abaye customary nonstandard division total → (nonstandard=2 ↔ customary=0) := by
  unfold budget at *
  grind

theorem noFourthRole (customary : Nat) (nonstandard : Nat) (division : Nat) (total : Nat) : budget abaye customary nonstandard division total → 0<customary → nonstandard≤1 ∧ customary≤2 := by
  unfold budget at *
  grind

end Talmud.ThreeBowingMentions
