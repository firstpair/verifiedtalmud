import VerifiedTalmud.Catalog

namespace Talmud.AncestralFieldRestriction
open Catalog

/- SOURCE: Bava Metzia 101a:8–14.
MODELING: Compare the broad geographical understanding of Yehuda's field with the later reconstruction requiring actual ancestry and seizure. Keep the specified sharecropping arrangement throughout. -/

def geographic (p : Person) (inLand : Prop) := p=«rabbi-yehudah-b-ilai» ∧ inLand

def narrow (p : Person) (inLand : Prop) (ancestor : Prop) (seized : Prop) := p=«rabbi-yehudah-b-ilai» ∧ inLand ∧ ancestor ∧ seized

theorem pressureOnBroadReading (inLand : Prop) (ancestor : Prop) (seized : Prop) : geographic «rabbi-yehudah-b-ilai» inLand ∧ ¬narrow «rabbi-yehudah-b-ilai» inLand ancestor seized ↔ inLand ∧ (¬ancestor ∨ ¬seized) := by
  unfold geographic narrow at *
  grind

theorem independentLimits (inLand : Prop) : geographic «rabbi-yehudah-b-ilai» inLand → ¬narrow «rabbi-yehudah-b-ilai» inLand False True ∧ ¬narrow «rabbi-yehudah-b-ilai» inLand True False ∧ narrow «rabbi-yehudah-b-ilai» inLand True True := by
  unfold geographic narrow at *
  grind

end Talmud.AncestralFieldRestriction
