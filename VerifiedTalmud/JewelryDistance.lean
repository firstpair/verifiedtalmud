import VerifiedTalmud.Catalog

namespace Talmud.JewelryDistance
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:1:6.
MODELING: Abba’s risk scenario involves removal, forgetting and carrying four cubits. This is a trigger for the cited concern, not a full liability test. -/

def risk (p : Person) (cubits : Nat) (removed : Prop) (forgot : Prop) := p=«rabbi-abba» ∧ removed ∧ forgot ∧ 4≤cubits

theorem decisiveDistance (cubits : Nat) (removed : Prop) (forgot : Prop) : ¬risk «rabbi-abba» cubits removed forgot ∧ risk «rabbi-abba» (cubits+1) removed forgot ↔ cubits=3 ∧ removed ∧ forgot := by
  unfold risk at *
  grind

theorem persistence (cubits : Nat) (removed : Prop) (forgot : Prop) : risk «rabbi-abba» cubits removed forgot → risk «rabbi-abba» (cubits+1) removed forgot := by
  unfold risk at *
  grind

end Talmud.JewelryDistance
