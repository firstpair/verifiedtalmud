import VerifiedTalmud.Catalog

namespace Talmud.JubileeAndDebt
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:3:4.
MODELING: Connect Rabbi's Jubilee criterion with Yose's revised account of remission. All predicates other than jubilee denote biblical rather than rabbinic force. Keep tithes independent. -/

def cycle (p : Person) (jubilee : Prop) (sabbatical : Prop) := p=rabi ∧ (sabbatical ↔ jubilee)

def debt (sabbatical : Prop) (domestic : Prop) (foreign : Prop) := (domestic ↔ sabbatical) ∧ (foreign ↔ sabbatical)

theorem equalForce (jubilee : Prop) (sabbatical : Prop) (domestic : Prop) (foreign : Prop) : cycle rabi jubilee sabbatical → debt sabbatical domestic foreign → (domestic ↔ jubilee) ∧ (foreign ↔ domestic) := by
  unfold cycle debt at *
  grind

theorem tithesCannotDecide (jubilee : Prop) (tithes : Prop) : tithes → ¬jubilee → cycle rabi jubilee False ∧ debt False False False ∧ ¬(tithes → jubilee) := by
  unfold cycle debt at *
  grind

end Talmud.JubileeAndDebt
