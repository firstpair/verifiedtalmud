import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:1:8. Rabbi Yoḥanan reports an initial ban on two sources of curdling material and later permission for just one.
MODEL: Treat the two sources as possible independent components and test only this historical change.
-/
namespace Talmud.CurdlingRevision
open Catalog

def test (v : Person) (n g l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬g ∧ (n → l))

theorem criterion (n g : Prop) :
    test «rabbi-yochanan-b-napacha» n g True ∧ ¬test «rabbi-yochanan-b-napacha» n g False ↔ n ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (n g : Prop) :
    ¬test «rabbi-yochanan-b-napacha» n g True ∧ ¬test «rabbi-yochanan-b-napacha» n g False ↔ g := by
  simp [test] at * <;> grind

end Talmud.CurdlingRevision
