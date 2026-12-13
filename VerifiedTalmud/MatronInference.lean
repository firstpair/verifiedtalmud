import VerifiedTalmud.Catalog

namespace Talmud.MatronInference
open Catalog

/- SOURCE: Berakhot 55a:6.
MODELING: Judah son of Ilai rejects both occupations and offers an alternative explanation for his appearance. Test the effect of adding this third option to an assumed exhaustive list. -/

def reply (p : Person) (looks : Prop) (first : Prop) (second : Prop) := p=«rabbi-yehudah-b-ilai» ∧ looks ∧ ¬first ∧ ¬second

def complete (looks : Prop) (first : Prop) (second : Prop) (other : Prop) := looks → first ∨ second ∨ other

theorem appearanceInsufficient (looks : Prop) (first : Prop) (second : Prop) : reply «rabbi-yehudah-b-ilai» looks first second → ¬(looks → first ∨ second) := by
  unfold reply at *
  grind

theorem exhaustiveList (looks : Prop) (first : Prop) (second : Prop) (other : Prop) : reply «rabbi-yehudah-b-ilai» looks first second → (complete looks first second other ↔ other) := by
  unfold reply complete at *
  grind

end Talmud.MatronInference
