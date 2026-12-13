import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:2:3. Isaac on total loss of an orchard or water source in 9:2:2–3, with the designation condition of 9:2:1.
MODEL: Distinguish the complete-loss case from the reported residual examples. Do not interpolate a density cutoff.
-/
namespace Talmud.OrchardLoss
open Catalog

def deduct (v : Person) (specific : Prop) (remaining : Nat) :=
  v = «rabbi-yitzhak» ∧ specific ∧ remaining = 0

theorem matters (n : Nat) :
    (deduct «rabbi-yitzhak» True n ↔ deduct «rabbi-yitzhak» False n) ↔ 0 < n := by
  simp [deduct]; omega

theorem residual (specific : Prop) (area : Nat) (a : 0 < area) :
    ¬ deduct «rabbi-yitzhak» specific (10*area) ∧
    (deduct «rabbi-yitzhak» specific 0 ↔ specific) := by
  simp [deduct]; omega

theorem source (n : Nat) (h : 0 < n) :
    ¬ ∃ s, deduct «rabbi-yitzhak» s n := by
  simp [deduct]; omega

end Talmud.OrchardLoss
