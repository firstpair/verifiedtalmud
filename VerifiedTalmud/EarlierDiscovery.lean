import VerifiedTalmud.Catalog

namespace Talmud.EarlierDiscovery
open Catalog

/- SOURCE: Ketubot 45a:6–7.
MODELING: For a preappointment offense, Shimon distinguishes awareness before appointment from discovery afterward. Times are strictly ordered in the examples. -/

def earlierDiscovery (p : Person) (act : Nat) (aware : Nat) (office : Nat) := p=«shimon-bar-yochai» ∧ (act<office ∧ aware<office)

theorem criterion (act : Nat) (aware : Nat) (office : Nat) : earlierDiscovery «shimon-bar-yochai» act aware office ↔ max act aware<office := by
  unfold earlierDiscovery at *
  grind

theorem consequence (act : Nat) (aware : Nat) (office : Nat) (h : earlierDiscovery «shimon-bar-yochai» act aware office) (k : Nat) : ¬earlierDiscovery «shimon-bar-yochai» act (aware+k) office ↔ office-aware≤k := by
  unfold earlierDiscovery at *
  grind

end Talmud.EarlierDiscovery
