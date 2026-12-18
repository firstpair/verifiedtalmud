import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SurplusDailyRedemption
open Catalog

/- SOURCE: Menachot 79b:10–11.
MODELING: Use Johanan's report about unused daily offerings. Express the proposed grazing distinction as a possible explanation for Shimon's restriction, without a general redemption rule. -/

def strict (p : Person) (unused : Prop) (whole : Prop) (redeem : Prop) := p=«shimon-bar-yochai» ∧ (unused ∧ whole → ¬redeem)

def sages (unused : Prop) (whole : Prop) (redeem : Prop) := unused ∧ whole → redeem

def exceptional (unused : Prop) (whole : Prop) (alternative : Prop) := unused ∧ whole → alternative

def transmission : List Person := [«rav-idi-bar-avin-unspecified», «rav-amram», «rabbi-yitzhak», «rabbi-yochanan-b-napacha»]

theorem whereRulingsClash (unused : Prop) (whole : Prop) (redeem : Prop) : (transmission = [«rav-idi-bar-avin-unspecified», «rav-amram», «rabbi-yitzhak», «rabbi-yochanan-b-napacha»] ∧ transmission.Nodup) ∧
    (strict «shimon-bar-yochai» unused whole redeem ∧ sages unused whole redeem ↔ ¬unused ∨ ¬whole) := by
  refine ⟨by decide, ?_⟩
  unfold strict sages at *
  grind

theorem alternativeWithoutRedemption (unused : Prop) (whole : Prop) (redeem : Prop) (alternative : Prop) : strict «shimon-bar-yochai» unused whole redeem → exceptional unused whole alternative → unused → whole → ¬redeem ∧ alternative := by
  unfold strict exceptional at *
  grind

end Talmud.SurplusDailyRedemption
