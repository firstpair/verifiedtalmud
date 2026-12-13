import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 2:3:4. Rabbi Yehoshua ben Levi measures a greeting between people, Rabbi Yoḥanan a student’s greeting to a teacher.
MODEL: Treat both greeting durations as variables in one time unit. The text gives no numerical conversion from either to the path example.
-/
namespace Talmud.GreetingLengths
open Catalog

def test (v : Person) (ordinary respectful delay : Nat) := (if v=«rabbi-yehoshua-b-levi» then ordinary else respectful)≤delay

theorem separation (a b t : Nat) :
    test «rabbi-yehoshua-b-levi» a b t ∧ ¬test «rabbi-yochanan-b-napacha» a b t ↔ a≤t ∧ t<b := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem equality (a b : Nat) :
    (∀ t, test «rabbi-yehoshua-b-levi» a b t ↔ test «rabbi-yochanan-b-napacha» a b t) ↔ a=b := by
  constructor
  · intro h; have p:=h a; have q:=h b; simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»] at p q; omega
  · intro h t; simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»,h]

end Talmud.GreetingLengths
