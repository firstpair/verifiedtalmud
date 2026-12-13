import VerifiedTalmud.Catalog

namespace Talmud.AssistanceAndStudy
open Catalog

/- SOURCE: Sukkah 52b:1–2.
MODELING: Keep Resh Lakish's necessary condition separate from the school teaching about study. Test the extra bridge that either image of defeat counts as overcoming the inclination. -/

def aid (p : Person) (overcame : Prop) (help : Prop) := p=«rabbi-shimon-b-lakish» ∧ (overcame → help)

def school (study : Prop) (stone : Prop) (iron : Prop) (softened : Prop) (broken : Prop) := study → (stone → softened) ∧ (iron → broken)

def bridge (overcame : Prop) (softened : Prop) (broken : Prop) := softened ∨ broken → overcame

theorem conditionalSynthesis (overcame : Prop) (help : Prop) (study : Prop) (stone : Prop) (iron : Prop) (softened : Prop) (broken : Prop) : aid «rabbi-shimon-b-lakish» overcame help → school study stone iron softened broken → bridge overcame softened broken → study → stone ∨ iron → help := by
  unfold aid school bridge at *
  grind

theorem loadOnTheBridge (overcame : Prop) (help : Prop) (study : Prop) (stone : Prop) (iron : Prop) (softened : Prop) (broken : Prop) : aid «rabbi-shimon-b-lakish» overcame help → school study stone iron softened broken → ¬help → study → stone ∨ iron → ¬bridge overcame softened broken := by
  unfold aid school bridge at *
  grind

end Talmud.AssistanceAndStudy
