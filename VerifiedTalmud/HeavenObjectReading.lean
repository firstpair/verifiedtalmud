import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 12a:20. Rabbi Akiva answers Rabbi Yishmael with the object markers for heaven and earth.
MODEL: Model each marker as forcing the object reading for its noun. Without a marker the reading stays possible, not required.
-/
namespace Talmud.HeavenObjectReading
open Catalog

def test (v w : Person) (a b h e : Prop) := v=«rabbi-yishmael-b-elisha» ∧ w=«rabbi-akiva» ∧ ((a → h) ∧ (b → e))

theorem criterion (a b h e : Prop) (q : test «rabbi-yishmael-b-elisha» «rabbi-akiva» a b h e) :
    (a ∧ b → h ∧ e) ∧ (¬h ∨ ¬e → ¬(a ∧ b)) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yishmael-b-elisha» «rabbi-akiva» a b False True ∧ test «rabbi-yishmael-b-elisha» «rabbi-akiva» a b True False ↔ ¬a ∧ ¬b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.HeavenObjectReading
