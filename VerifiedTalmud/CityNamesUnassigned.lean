import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 11a:19. Rav and Shmuel divide over Pithom and Raamses as the primary name. Each derives the other from what happened to the construction.
MODEL: Let the switch mean Rav chose Pithom. True in the last argument represents primary Pithom with collapse explaining the other name. Neither assignment is preferred.
-/
namespace Talmud.CityNamesUnassigned
open Catalog

def test (v : Person) (switch pithom : Prop) := v=«rav» ∧ (switch ↔ pithom) ∨ v=«shmuel-(amora)» ∧ (¬switch ↔ pithom)

theorem criterion (s p q : Prop) (h : test «rav» s p) (k : test «shmuel-(amora)» s q) :
    (p ↔ ¬q) ∧ ¬(p ∧ q) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p q : Prop) :
    (∃ s : Prop, test «rav» s p ∧ test «shmuel-(amora)» s q) ↔ (p ↔ ¬q) := by
  constructor
  · rintro ⟨s,h,k⟩
    exact (criterion s p q h k).1
  · intro h
    exact ⟨p,by simp [test,«rav»,«shmuel-(amora)»] <;> grind⟩

end Talmud.CityNamesUnassigned
