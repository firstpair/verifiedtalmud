import VerifiedTalmud.Catalog

namespace Talmud.BranchConditions
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 2:1:10.
MODELING: Compare Yohanan’s three requirements with Eleazar’s explicit permission even at the opposite extreme. No interpolation needed for intermediate cases. -/

def narrow (p : Person) (singles : Prop) (publicPlace : Prop) (remainder : Prop) := p=«rabbi-yochanan-b-napacha» ∧ singles ∧ publicPlace ∧ remainder

def extreme (p : Person) (singles : Prop) (publicPlace : Prop) (remainder : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬singles ∧ ¬publicPlace ∧ ¬remainder

theorem sharpContrast (singles : Prop) (publicPlace : Prop) (remainder : Prop) : extreme «rabbi-elazar-b-pedat» singles publicPlace remainder → ¬narrow «rabbi-yochanan-b-napacha» singles publicPlace remainder ∧ ¬(singles ∨ publicPlace ∨ remainder) := by
  unfold narrow extreme at *
  grind

theorem middleCase (singles : Prop) (publicPlace : Prop) (remainder : Prop) : singles → ¬remainder → ¬narrow «rabbi-yochanan-b-napacha» singles publicPlace remainder ∧ ¬extreme «rabbi-elazar-b-pedat» singles publicPlace remainder := by
  unfold narrow extreme at *
  grind

end Talmud.BranchConditions
