import VerifiedTalmud.Catalog

namespace Talmud.GatheringHour
open Catalog

/- SOURCE: Shabbat 86b:2.
MODELING: Use Isaac’s unqualified name without inferring an era. Use ordered slots with morning as first public slot. Represent Isaac’s concern for a common gathering by strictly earlier completion of immersion. -/

def ready (p : Person) (immersion : Nat) (gathering : Nat) (morning : Nat) := p=«rabbi-yitzhak» ∧ morning≤gathering ∧ immersion<gathering

theorem morningChoice (immersion : Nat) (morning : Nat) : ready «rabbi-yitzhak» immersion morning morning ↔ immersion<morning := by
  unfold ready at *
  grind

theorem earliestDelay (immersion : Nat) (gathering : Nat) (morning : Nat) : immersion=morning → ready «rabbi-yitzhak» immersion (morning+1) morning ∧ (ready «rabbi-yitzhak» immersion gathering morning → morning+1≤gathering) := by
  unfold ready at *
  grind

end Talmud.GatheringHour
