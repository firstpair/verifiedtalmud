import VerifiedTalmud.Catalog

namespace Talmud.MustardRulings
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:7.
MODELING: Lakish offers a conditional ruling. Compare to Yohanan’s public ruling for the collective view assuming opposing decisions on identical cases. -/

def offer (p : Person) (brought : Prop) (judah : Prop) := p=«rabbi-shimon-b-lakish» ∧ (brought → judah)

def publicRule (p : Person) (collective : Prop) := p=«rabbi-yochanan-b-napacha» ∧ collective

def different (judah : Prop) (collective : Prop) := ¬(judah ∧ collective)

theorem commonDecision (brought : Prop) (judah : Prop) (collective : Prop) : offer «rabbi-shimon-b-lakish» brought judah → publicRule «rabbi-yochanan-b-napacha» collective → different judah collective → ¬brought := by
  unfold offer publicRule different at *
  grind

theorem notAnEnactedRuling (brought : Prop) : ¬brought → offer «rabbi-shimon-b-lakish» brought False ∧ offer «rabbi-shimon-b-lakish» brought True := by
  unfold offer at *
  grind

end Talmud.MustardRulings
