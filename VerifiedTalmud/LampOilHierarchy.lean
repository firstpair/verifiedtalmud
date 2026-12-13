import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 24b:5. Rabbi Yishmael excludes tar while Rabbi Tarfon admits only olive oil.
MODEL: Take the Sages’ listed oils and olive oil as the comparison class, assuming no additional exclusion on Rabbi Yishmael’s side.
-/
namespace Talmud.LampOilHierarchy
open Catalog

def test (v : Person) (olive tar other used : Nat) := (v=«rabbi-yishmael-b-elisha» ∧ used+tar=olive+tar+other) ∨ (v=«rabbi-tarfon» ∧ used=olive)

theorem criterion (o t x a b : Nat) (h : test «rabbi-yishmael-b-elisha» o t x a) (k : test «rabbi-tarfon» o t x b) :
    a-b=x ∧ o+t+x-a=t := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-tarfon»] at * <;> grind

theorem boundary (o t x a b : Nat) (h : test «rabbi-yishmael-b-elisha» o t x a) (k : test «rabbi-tarfon» o t x b) :
    b<a ∧ a<o+t+x ↔ t>0 ∧ x>0 := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-tarfon»] at * <;> grind

end Talmud.LampOilHierarchy
