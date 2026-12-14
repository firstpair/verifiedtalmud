import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousScope
open Catalog

/- SOURCE: Yevamot 33a:8–10.
MODELING: Model the proposed explanation of Shimon by Hiyya in the two settings of simultaneous and inclusive prohibitions. Compare an unconditional single count. Do not infer the historical wording of either oath. -/

def account (reader teacher : Person) (s d : Prop) := reader=«rabbi-chiyya» ∧ teacher=«shimon-bar-yochai» ∧ (d ↔ s)

def single (double : Prop) := ¬double

theorem consistencyOfAReport (simultaneous : Prop) (double : Prop) : account «rabbi-chiyya» «shimon-bar-yochai» simultaneous double → (single double ↔ ¬simultaneous) := by
  unfold account single at *
  grind

theorem acrossCases  : account «rabbi-chiyya» «shimon-bar-yochai» False False ∧ account «rabbi-chiyya» «shimon-bar-yochai» True True ∧ ¬account «rabbi-chiyya» «shimon-bar-yochai» True False := by
  unfold account at *
  grind

end Talmud.SimultaneousScope
