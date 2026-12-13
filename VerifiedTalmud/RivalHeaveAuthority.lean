import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:2:3. Rabbi Yohanan’s report denies designation by either party in the discussed disputed property.
MODEL: Test the split of authority when title and possession are both required. Treat this as an explanation of the no-despair branch only.
-/
namespace Talmud.RivalHeaveAuthority
open Catalog

def test (v : Person) (t p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬(t ∧ p) ∧ ¬(¬t ∧ ¬p))

theorem criterion (t p : Prop) :
    test «rabbi-yochanan-b-napacha» t p ↔ (t ↔ ¬p) := by
  simp [test] at * <;> grind

theorem boundary (t p x : Prop) (q : test «rabbi-yochanan-b-napacha» t p) :
    test «rabbi-yochanan-b-napacha» t x ↔ x=p := by
  simp [test] at * <;> grind

end Talmud.RivalHeaveAuthority
