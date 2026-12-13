import VerifiedTalmud.Catalog

namespace Talmud.MaternalAddress
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 1:4:3.
MODELING: Separate actual address without offense under Lakish from suitability for the address under Abun. -/

def actual (p : Person) (addressed : Prop) (offended : Prop) := p=«rabbi-shimon-b-lakish» ∧ addressed ∧ ¬offended

def norm (p : Person) (suitable : Prop) := p=«rabbi-abun-jerusalem» ∧ suitable

theorem subjectiveGap (addressed : Prop) (offended : Prop) (suitable : Prop) : norm «rabbi-abun-jerusalem» suitable → (¬actual «rabbi-shimon-b-lakish» addressed offended ↔ ¬addressed ∨ offended) := by
  unfold actual norm at *
  grind

theorem differencePersists (addressed : Prop) (offended : Prop) (suitable : Prop) : ¬offended → ((actual «rabbi-shimon-b-lakish» addressed offended ↔ norm «rabbi-abun-jerusalem» suitable) ↔ (addressed ↔ suitable)) := by
  unfold actual norm at *
  grind

end Talmud.MaternalAddress
