import VerifiedTalmud.Catalog

namespace Talmud.MountainPossession
open Catalog

/- SOURCE: Bava Kamma 81b:5.
MODELING: Shimon ben Elazar’s mountain rule concerns presumptive participation of a given tribe. Local means the tribe receiving this territory. -/

def included (p : Person) (attached : Prop) (localTribe : Prop) := p=«rabbi-shimon-b-elazar» ∧ (¬attached ∨ (attached ∧ localTribe))

theorem excludedTribes (attached : Prop) (localTribe : Prop) : ¬included «rabbi-shimon-b-elazar» attached localTribe ↔ attached ∧ ¬localTribe := by
  unfold included at *
  grind

theorem effectOfDetachment (localTribe : Prop) : (included «rabbi-shimon-b-elazar» False localTribe ↔ included «rabbi-shimon-b-elazar» True localTribe) ↔ localTribe := by
  unfold included at *
  grind

end Talmud.MountainPossession
