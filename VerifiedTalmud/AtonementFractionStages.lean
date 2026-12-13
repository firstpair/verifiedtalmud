import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:1:8. Rabbi Elazar ben Azarya answers concerning Rabbi Yishmael’s divisions with halves for one class and thirds for desecration.
MODEL: Use sixths to compare the first two stages, counting repentance with the Day as one stage and suffering as the next. Model only the text’s stated fractions.
-/
namespace Talmud.AtonementFractionStages
open Catalog

def test (v w : Person) (d : Prop) (n x : Nat) := v=«rabbi-elazar-b-azaryah» ∧ w=«rabbi-yishmael-b-elisha» ∧ (n≤2 ∧ (d ∧ x=2*n ∨ ¬d ∧ x=3*n))

theorem criterion (n x y : Nat) (h : test «rabbi-elazar-b-azaryah» «rabbi-yishmael-b-elisha» True n x) (q : test «rabbi-elazar-b-azaryah» «rabbi-yishmael-b-elisha» False n y) :
    y-x=n ∧ 3*x=2*y := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (n x : Nat) (h : test «rabbi-elazar-b-azaryah» «rabbi-yishmael-b-elisha» False n x) :
    x=6 ↔ test «rabbi-elazar-b-azaryah» «rabbi-yishmael-b-elisha» True n 4 := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.AtonementFractionStages
