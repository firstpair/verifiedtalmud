import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:4:4. Zeira reports Rabbi Ḥanina’s explanation that a community is judged by its majority rather than its leaders.
MODEL: Model a strict numerical majority only. The two categories and a possible shift are analytic assumptions, not a claim about weather.
-/
namespace Talmud.SepphorisMajority
open Catalog

def test (v : Person) (favorable other : Nat) := v=«rav-zera» ∧ other<favorable

theorem criterion (f o k : Nat) (_h : test «rav-zera» f o) :
    ¬test «rav-zera» (f-k) (o+k) ↔ f-o≤2*k := by
  simp [test] at * <;> grind

theorem boundary (f o k : Nat) (_h : ¬test «rav-zera» f o) :
    test «rav-zera» (f+k) o ↔ o-f<k := by
  simp [test] at * <;> grind

end Talmud.SepphorisMajority
