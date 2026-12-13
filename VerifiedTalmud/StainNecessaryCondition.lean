import VerifiedTalmud.Catalog
/-! 58a:2. Formalize Rabbi Neḥemya’s one-way implication as cited by Rav Ashi in his explanation of Shmuel. -/
namespace Talmud.StainNecessaryCondition
open Catalog

def compatible (p : Person) (susceptible stained : Prop) :=
  p = «rabbi-nehemiyah» ∧ (¬ susceptible → ¬ stained)
theorem prerequisite (s t : Prop) (h : compatible «rabbi-nehemiyah» s t) : t → s := by
  intro u
  exact Classical.byContradiction (fun z => h.2 z u)
theorem noConverse : ¬ (∀ s t : Prop, compatible «rabbi-nehemiyah» s t → s → t) := by
  intro h
  exact h True False ⟨rfl,fun _ => id⟩ True.intro
theorem application (t : Prop) : compatible «rabbi-nehemiyah» False t ↔ ¬ t := by simp [compatible]

end Talmud.StainNecessaryCondition
