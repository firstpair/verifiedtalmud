import VerifiedTalmud.Catalog

namespace Talmud.WeddingRole
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:9:6.
MODELING: Distinguish the attendance inference from the explicit ban in the report transmitted by Abbahu. Treat an attendant as attending. -/

def lesser (attendant : Prop) (guest : Prop) (blocked : Prop) := (attendant → guest) ∧ (guest → blocked)

def report (p : Person) (attendant : Prop) (explicitBan : Prop) := p=«rabbi-abahu» ∧ (attendant → explicitBan)

theorem differentForce (attendant : Prop) (guest : Prop) (blocked : Prop) (explicitBan : Prop) : lesser attendant guest blocked → (¬report «rabbi-abahu» attendant explicitBan ↔ attendant ∧ blocked ∧ ¬explicitBan) := by
  unfold lesser report at *
  grind

theorem guestDistinction (attendant : Prop) (guest : Prop) (blocked : Prop) (explicitBan : Prop) : guest → ¬explicitBan → (lesser attendant guest blocked ∧ report «rabbi-abahu» attendant explicitBan ↔ blocked ∧ ¬attendant) := by
  unfold lesser report at *
  grind

end Talmud.WeddingRole
