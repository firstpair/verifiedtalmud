import VerifiedTalmud.Catalog

namespace Talmud.WhiteLaundry
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:9:1–3.
MODELING: Simeon ben Gamliel reports three days’ lead for white garments in his father’s household. The qualification excludes colored garments from that custom. Test observance of the reported lead as a minimum only. -/

def whiteLaundry (p : Person) (white : Prop) (handed : Nat) (sabbath : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (white ∧ handed+3≤sabbath)

theorem criterion (white : Prop) (handed : Nat) (sabbath : Nat) : whiteLaundry «rabban-shimon-b-gamliel-(ii)» white handed sabbath ∧ ¬whiteLaundry «rabban-shimon-b-gamliel-(ii)» white (handed+1) sabbath ↔ white ∧ handed+3=sabbath := by
  unfold whiteLaundry at *
  grind

theorem consequence (white : Prop) (sabbath : Nat) : whiteLaundry «rabban-shimon-b-gamliel-(ii)» white 0 sabbath ↔ white ∧ 3≤sabbath := by
  unfold whiteLaundry at *
  grind

end Talmud.WhiteLaundry
