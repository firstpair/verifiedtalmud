import VerifiedTalmud.Catalog

namespace Talmud.GardenersRecalculation
open Catalog

/- SOURCE: Gittin 14a:9–11.
MODELING: Distinguish the formal undertaking in Nahman's discussion with Rava from the assumed truth of the original five-unit calculation. Model a mistaken positive excess, not simple refusal. -/

def error (p : Person) (balance : Nat) (claimed : Nat) (formal : Prop) := p=«rav-nachman-b-yaakov» ∧ formal ∧ balance<claimed

def ledger (balance : Nat) (claimed : Nat) (missing : Nat) := balance+missing=claimed

theorem mistakeDespiteCeremony (balance : Nat) (claimed : Nat) (missing : Nat) (formal : Prop) : ledger balance claimed missing → formal → (error «rav-nachman-b-yaakov» balance claimed formal ↔ 0<missing) := by
  unfold error ledger at *
  grind

theorem entireDiscrepancy (balance : Nat) (claimed : Nat) (missing : Nat) (formal : Prop) : ledger balance claimed missing → balance=0 → claimed=5 → formal → error «rav-nachman-b-yaakov» balance claimed formal ∧ missing=5 := by
  unfold error ledger at *
  grind

end Talmud.GardenersRecalculation
