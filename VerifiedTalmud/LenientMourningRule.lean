import VerifiedTalmud.Catalog

namespace Talmud.LenientMourningRule
open Catalog

/- SOURCE: Chullin 50a:11–12.
MODELING: Compare the disputed ruling on Shimon in mourning with Shmuel's selection rule on the assumption Shimon is the lenient one. Keep the separate ritual fitness ruling out of this test. -/

def selection (p : Person) (lenient : Prop) (followed : Prop) := p=«shmuel-(amora)» ∧ (lenient → followed)

def yes (p : Person) (followed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ followed

def no (p : Person) (followed : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬followed

theorem resolvingTheSplit (lenient : Prop) (followed : Prop) : selection «shmuel-(amora)» lenient followed → lenient → yes «rabbi-yochanan-b-napacha» followed ∧ ¬no «rav-nachman-b-yaakov» followed := by
  unfold selection yes no at *
  grind

theorem dependenceOnIdentification (lenient : Prop) (followed : Prop) : no «rav-nachman-b-yaakov» followed → (selection «shmuel-(amora)» lenient followed ↔ ¬lenient) := by
  unfold selection no at *
  grind

end Talmud.LenientMourningRule
