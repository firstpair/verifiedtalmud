import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:5:7. Zeira as reported by Jonah joins one liable quarter of leaven with four other quarters.
MODEL: Scale by independent batches each using the stated ratio, without claiming a different legal threshold.
-/
namespace Talmud.LeavenBatchGrowth
open Catalog

def test (v : Person) (batches fresh total : Nat) := v=«rav-zera» ∧ fresh=4*batches ∧ total=batches+fresh

theorem criterion (b f t : Nat) (_h : test «rav-zera» b f t) :
    t=5*b ∧ 4*t=5*f := by
  simp [test] at * <;> grind

theorem boundary (b f t c g u : Nat) (_h : test «rav-zera» b f t) (_k : test «rav-zera» c g u) :
    test «rav-zera» (b+c) (f+g) (t+u) ∧ (t<u ↔ f<g) := by
  simp [test] at * <;> grind

end Talmud.LeavenBatchGrowth
