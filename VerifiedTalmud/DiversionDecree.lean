import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 106a:9-10. The Gemara reconstructs Rabbi Shimon ben Elazar’s reservation through diversion into a ditch.
MODEL: Limit the analogy to the specified water. Model the decree for partial washing separately from baseline fitness in the ground.
-/
namespace Talmud.DiversionDecree
open Catalog

def test (v : Person) (ground ditch whole : Prop) := ground ∧ (whole ∨ ¬ditch ∨ v≠«rabbi-shimon-b-elazar»)

theorem breakdown (g d : Prop) :
    test «rabbi-shimon-b-elazar» g d True ∧ ¬test «rabbi-shimon-b-elazar» g d False ↔ g ∧ d := by
  simp [test] at * <;> grind

theorem eliminate (g d : Prop) :
    (∀ w, test «rabbi-shimon-b-elazar» g d w) ↔ g ∧ ¬d := by
  constructor
  · intro h; simpa [test] using h False
  · rintro ⟨a,b⟩ w; exact ⟨a,Or.inr (Or.inl b)⟩

end Talmud.DiversionDecree
