import VerifiedTalmud.Catalog

namespace Talmud.RiverChannelReadings
open Catalog

/- SOURCE: Bava Kamma 61a:12–13.
MODELING: Compare the particular crossing grounds stated in Rav and Shmuel's readings. A riverbed is tested independently of water. No other ground of exemption is decided. -/

def bed (p : Person) (river : Prop) := p=rav ∧ river

def ditch (p : Person) (channel : Prop) (water : Prop) := p=«shmuel-(amora)» ∧ channel ∧ water

theorem dryCase (river : Prop) (channel : Prop) (water : Prop) : ¬water → ((bed rav river ∨ ditch «shmuel-(amora)» channel water) ↔ river) := by
  unfold bed ditch at *
  grind

theorem waterSensitivity (river : Prop) (channel : Prop) : ¬((bed rav river ∨ ditch «shmuel-(amora)» channel False) ↔ (bed rav river ∨ ditch «shmuel-(amora)» channel True)) ↔ channel ∧ ¬river := by
  unfold bed ditch at *
  grind

end Talmud.RiverChannelReadings
