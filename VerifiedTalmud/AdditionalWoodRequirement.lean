import VerifiedTalmud.Catalog

namespace Talmud.AdditionalWoodRequirement
open Catalog

/- SOURCE: Meilah 19b:7–8.
MODELING: In the vow case use two logs as the minimum and take Rava's additional wood under Rabbi's interpretation as a positive separate quantity in whole-log units. No standard size for the addition is asserted. -/

def vow (logs : Nat) := 2≤logs

def added (p : Person) (logs : Nat) (extraLogs : Nat) (total : Nat) := p=rava ∧ 0<extraLogs ∧ total=logs+extraLogs

theorem minimumCombinedSupply (logs : Nat) (extraLogs : Nat) (total : Nat) : vow logs → added rava logs extraLogs total → 3≤total ∧ logs<total := by
  unfold vow added at *
  grind

theorem forcedDivision (logs : Nat) (extraLogs : Nat) (total : Nat) : vow logs → added rava logs extraLogs total → (total=3 ↔ logs=2 ∧ extraLogs=1) := by
  unfold vow added at *
  grind

end Talmud.AdditionalWoodRequirement
