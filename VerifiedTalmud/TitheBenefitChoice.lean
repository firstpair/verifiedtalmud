import VerifiedTalmud.Catalog

namespace Talmud.TitheBenefitChoice
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:2:5.
MODELING: Model the last exchange as two readings of the recipient choice provision. Take compensated designation as the disputed additional case, leaving ordinary distribution free of compensation available. -/

def broad (p : Person) (freeChoice : Prop) := p=«rabbi-yose-b-chanina» ∧ freeChoice

def limited (p : Person) (freeChoice : Prop) (consideration : Prop) := p=«rabbi-yochanan-b-napacha» ∧ freeChoice ∧ ¬consideration

theorem scopeDifference (freeChoice : Prop) (consideration : Prop) : broad «rabbi-yose-b-chanina» freeChoice ∧ ¬limited «rabbi-yochanan-b-napacha» freeChoice consideration ↔ freeChoice ∧ consideration := by
  unfold broad limited at *
  grind

theorem noConverse (freeChoice : Prop) (consideration : Prop) : ¬limited «rabbi-yochanan-b-napacha» freeChoice consideration → (broad «rabbi-yose-b-chanina» freeChoice → consideration) ∧ ¬limited «rabbi-yochanan-b-napacha» False False ∧ ¬limited «rabbi-yochanan-b-napacha» True True := by
  unfold broad limited at *
  grind

end Talmud.TitheBenefitChoice
