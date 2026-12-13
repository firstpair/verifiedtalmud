import VerifiedTalmud.Catalog

namespace Talmud.DualUseGarments
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:7:16.
MODELING: Separate Shimon's night-garment premise from Ila's dual-use reply for the sages. Test classification of garments without deriving the whole dispute about women from one instance. -/

def exemptExample (p : Person) (dayWear : Prop) (nightWear : Prop) := p=«shimon-bar-yochai» ∧ nightWear ∧ ¬dayWear

def obligatoryExample (p : Person) (dayWear : Prop) (nightWear : Prop) := p=«rabbi-ila-jerusalem» ∧ dayWear ∧ nightWear

theorem exclusiveWitnesses (dayWear : Prop) (nightWear : Prop) : (exemptExample «shimon-bar-yochai» dayWear nightWear ∨ obligatoryExample «rabbi-ila-jerusalem» dayWear nightWear ↔ nightWear) ∧ ¬(exemptExample «shimon-bar-yochai» dayWear nightWear ∧ obligatoryExample «rabbi-ila-jerusalem» dayWear nightWear) := by
  unfold exemptExample obligatoryExample at *
  grind

theorem overbroadExtension (dayWear : Prop) (nightWear : Prop) : nightWear ∧ ¬exemptExample «shimon-bar-yochai» dayWear nightWear ↔ obligatoryExample «rabbi-ila-jerusalem» dayWear nightWear := by
  unfold exemptExample obligatoryExample at *
  grind

end Talmud.DualUseGarments
