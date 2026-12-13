import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 59a:4. Rabbi Elazar limits the stand-up objection to midras. Rabbi Yoḥanan extends it to corpse impurity.
MODEL: Model availability of the objection for an object needed for another task, not the object’s final status.
-/
namespace Talmud.ObjectPurpose
open Catalog

def test (v : Person) (corpse otherTask : Prop) := otherTask ∧ (¬corpse ∨ v=«rabbi-yochanan-b-napacha»)

theorem gap (c o : Prop) :
    (test «rabbi-yochanan-b-napacha» c o ∧ ¬test «rabbi-elazar-b-pedat» c o) ↔ c ∧ o := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem recover (c o : Prop) :
    (test «rabbi-elazar-b-pedat» c o ∨ test «rabbi-elazar-b-pedat» (¬c) o) ↔ test «rabbi-yochanan-b-napacha» c o := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ObjectPurpose
