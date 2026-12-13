import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:3:8. Rabbi Yehuda ben Pazi reads Rachel’s singular request as foretelling one further son.
MODEL: Count sons only and interpret another as exactly one following the request rather than an indefinite lower bound. Separate the prediction from its historical fulfillment.
-/
namespace Talmud.RachelSingularForecast
open Catalog

def test (v w : Person) (x y : Nat) := v=«rabbi-yehudah-b-pazi» ∧ w=«rachel» ∧ (x<y ∧ ¬(x+2≤y))

theorem criterion (x y : Nat) (h : test «rabbi-yehudah-b-pazi» «rachel» x y) :
    y=x+1 ∧ ¬test «rabbi-yehudah-b-pazi» «rachel» x (y+1) := by
  simp [test,«rabbi-yehudah-b-pazi»,«rachel»] at * <;> omega

theorem boundary (x y z : Nat) (h : test «rabbi-yehudah-b-pazi» «rachel» x z) (a : x≤y) (b : y≤z) :
    (y=x ∨ y=z) ∧ (test «rabbi-yehudah-b-pazi» «rachel» y z ↔ y=x) := by
  simp [test,«rabbi-yehudah-b-pazi»,«rachel»] at * <;> omega

end Talmud.RachelSingularForecast
