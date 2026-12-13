import VerifiedTalmud.Catalog

namespace Talmud.RetentionNotSigning
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:3:5.
MODELING: Model the apparent contradiction conditional on prohibited signing defeating credibility. Haggai moves the ban to retention. -/

def trust (p : Person) (trusted : Prop) := p=rav ∧ trusted

def correction (p : Person) (signBan : Prop) (keepBan : Prop) := p=«rabbi-haggai» ∧ ¬signBan ∧ keepBan

def objection (signBan : Prop) (trusted : Prop) := signBan → ¬trusted

theorem reconciliation (signBan : Prop) (keepBan : Prop) (trusted : Prop) : trust rav trusted → correction «rabbi-haggai» signBan keepBan → objection signBan trusted ∧ keepBan := by
  unfold trust correction objection at *
  grind

theorem requiredDistinction (signBan : Prop) (keepBan : Prop) (trusted : Prop) : keepBan → trust rav trusted → (objection signBan trusted ↔ correction «rabbi-haggai» signBan keepBan) := by
  unfold trust correction objection at *
  grind

end Talmud.RetentionNotSigning
