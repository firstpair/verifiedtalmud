import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 9:3:4. Rabbi Yoḥanan’s water and fruit cases distinguish treatment before designation from prior designation followed by rejection.
MODEL: Model the common timing rule using strict precedence at impurity and a completed remedial step. Treat simultaneous designation as outside the prior class.
-/
namespace Talmud.PriorDesignationBarrier
open Catalog

def test (v : Person) (r : Prop) (i t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (r ∧ ¬(t<i))

theorem criterion (i t k : Nat) (h : test «rabbi-yochanan-b-napacha» True i t) :
    ¬test «rabbi-yochanan-b-napacha» True (i+k) t ↔ t-i<k := by
  simp [test] at * <;> grind

theorem boundary (i t k : Nat) (_h : ¬test «rabbi-yochanan-b-napacha» True i t) :
    test «rabbi-yochanan-b-napacha» True i (t+k) ↔ i-t≤k := by
  simp [test] at * <;> grind

end Talmud.PriorDesignationBarrier
