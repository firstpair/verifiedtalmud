import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 7a:22. Reish Lakish rates inner reproof above a hundred external penalties.
MODEL: Use an illustrative integer scale with a constant positive unit for external penalties. Do not infer an exact psychological ratio.
-/
namespace Talmud.InnerReproofBound
open Catalog

def test (v : Person) (inner unit : Nat) := v=«rabbi-shimon-b-lakish» ∧ unit>0 ∧ inner>100*unit

theorem criterion (i u : Nat) (h : test «rabbi-shimon-b-lakish» i u) :
    i-u>99*u ∧ i≥101 := by
  simp [test] at * <;> grind

theorem boundary :
    test «rabbi-shimon-b-lakish» 101 1 ∧ test «rabbi-shimon-b-lakish» 202 1 ∧ 101<202 := by
  simp [test] at * <;> grind

end Talmud.InnerReproofBound
