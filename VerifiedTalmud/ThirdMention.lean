import VerifiedTalmud.Catalog

namespace Talmud.ThirdMention
open Catalog

/- SOURCE: Keritot 4b:22–27.
MODELING: Test only the disputed third assignment in Rava’s list. Require an applicable consequence not independently supplied for exudate. Covering denotes availability as an alternative assignment. -/

def initial (p : Person) (exudate : Prop) (independent : Prop) := p=rava ∧ exudate ∧ ¬independent

def yehuda (p : Person) (exudate : Prop) (independent : Prop) := p=«rabbi-yehudah-b-ilai» ∧ exudate ∧ independent

def revised (p : Person) (covering : Prop) := p=rava ∧ covering

theorem separateObjections (exudate : Prop) (independent : Prop) : (¬exudate ∨ yehuda «rabbi-yehudah-b-ilai» exudate independent) → ¬initial rava exudate independent := by
  unfold initial yehuda at *
  grind

theorem whatRevisionNeeds (exudate : Prop) (independent : Prop) (covering : Prop) : (¬exudate ∨ yehuda «rabbi-yehudah-b-ilai» exudate independent) → ((initial rava exudate independent ∨ revised rava covering) ↔ covering) := by
  unfold initial yehuda revised at *
  grind

end Talmud.ThirdMention
