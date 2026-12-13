import VerifiedTalmud.Catalog

namespace Talmud.HolyAdjective
open Catalog

/- SOURCE: Kiddushin 57b:6–7.
MODELING: Test whether holy status entails redeemability. Distinguish the nominal form from the adjective as the reply does. -/

def general (holy : Prop) (transfer : Prop) := holy → transfer

def limited (holy : Prop) (noun : Prop) (transfer : Prop) := holy ∧ noun → transfer

theorem failedExtension (holy : Prop) (noun : Prop) (transfer : Prop) : holy → ¬transfer → (limited holy noun transfer ↔ ¬noun) := by
  unfold limited at *
  grind

theorem scopeOnly (noun : Prop) : ¬noun → limited True noun True ∧ limited True noun False := by
  unfold limited at *
  grind

end Talmud.HolyAdjective
