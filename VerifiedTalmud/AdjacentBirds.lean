import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 3a:11-12. Reish Lakish explains Rabbi Meir’s reading of birds by their juxtaposition with hair in Daniel.
MODEL: Trace only this argument. Assume the speaker’s association and the inference from hair growth to a nazirite vow are independently required.
-/
namespace Talmud.AdjacentBirds
open Catalog

def test (v : Person) (association proximity hair : Prop) := v=«rabbi-meir» ∧ association ∧ proximity ∧ hair

theorem diagnosis (p h : Prop) :
    (test «rabbi-meir» True p h ↔ test «rabbi-meir» False p h) ↔ ¬p ∨ ¬h := by
  simp [test] at * <;> grind

theorem distinct :
    ¬∃ f : Prop → Prop, ∀ a h, (f True ↔ test «rabbi-meir» a True h) := by
  rintro ⟨f,k⟩; have x:=k True True; have y:=k False True; simp [test] at x y; contradiction

end Talmud.AdjacentBirds
