import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 87a:2-3. The teaching contrasts the favor shown to Ahab with its refusal to Moses.
MODEL: Test whether receiving present favor predicts the benefit assigned by this teaching. Scope is restricted to the two narrative judgments and excludes the English explanation about the world to come.
-/
namespace Talmud.FavorParadox
open Catalog

def test (v : Person) (f g : Prop) := v=«ahab» ∧ f ∧ ¬g ∨ v=«moses» ∧ ¬f ∧ g

theorem criterion (f g : Prop) (h : test «ahab» f g ∨ test «moses» f g) :
    ¬(f ↔ g) ∧ (¬f ↔ g) := by
  simp [test,«ahab»,«moses»] at * <;> grind

theorem boundary (f g a b : Prop) (h : test «ahab» f g) (q : test «moses» a b) :
    (f ↔ b) ∧ (g ↔ a) ∧ ¬((f → g) ∨ (b → a)) := by
  simp [test,«ahab»,«moses»] at * <;> grind

end Talmud.FavorParadox
