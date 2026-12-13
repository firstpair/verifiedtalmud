import VerifiedTalmud.Catalog

namespace Talmud.NewPot
open Catalog

/- SOURCE: Beitzah 34a:7.
MODELING: Reish Lakish invokes the first firing of a new pot. Other actions in the discussion are excluded. -/

def potCase (p : Person) (newPot : Prop) (heat : Prop) := p=«rabbi-shimon-b-lakish» ∧ (newPot ∧ heat)

theorem criterion (heat : Prop) : potCase «rabbi-shimon-b-lakish» True heat ∧ ¬potCase «rabbi-shimon-b-lakish» False heat ↔ heat := by
  unfold potCase at *
  grind

theorem consequence (newPot : Prop) (heat : Prop) (extra : Prop) : potCase «rabbi-shimon-b-lakish» newPot (heat ∨ extra) ↔ potCase «rabbi-shimon-b-lakish» newPot heat ∨ potCase «rabbi-shimon-b-lakish» newPot extra := by
  unfold potCase at *
  grind

end Talmud.NewPot
