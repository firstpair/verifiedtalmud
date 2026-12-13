import VerifiedTalmud.Catalog

namespace Talmud.DoubleTwilight
open Catalog

/- SOURCE: Berakhot 3b:26.
MODELING: Rava’s two transitions expressed by day status immediately before and after. No precise moment of twilight selected. -/

def neshef (p : Person) (wasDay : Prop) (nowDay : Prop) := p=rava ∧ ((wasDay ∧ ¬nowDay) ∨ (¬wasDay ∧ nowDay))

theorem reversibility (wasDay : Prop) (nowDay : Prop) : neshef rava wasDay nowDay ↔ neshef rava nowDay wasDay := by
  unfold neshef at *
  grind

theorem disambiguation (wasDay : Prop) (nowDay : Prop) : neshef rava wasDay nowDay → (nowDay ↔ ¬wasDay) := by
  unfold neshef at *
  grind

end Talmud.DoubleTwilight
