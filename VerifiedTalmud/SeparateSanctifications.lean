import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 102b:2-3. Rav Sheshet separates two observances. The Gemara distinguishes the one-cup exception at the end of Shabbat.
MODEL: Model only the two services in the scarcity objection. Assume using separate cups whenever possible.
-/
namespace Talmud.SeparateSanctifications
open Catalog

def test (v : Person) (cups used : Nat) := v=«rav-sheshet» ∧ 0<cups ∧ used=min cups 2

theorem forced (c u : Nat) (h : test «rav-sheshet» c u) :
    u=1 ↔ c=1 := by
  simp [test] at * <;> omega

theorem saturation (c u : Nat) (h : test «rav-sheshet» c u) :
    test «rav-sheshet» (c+1) u ↔ 2≤c := by
  simp [test] at * <;> omega

end Talmud.SeparateSanctifications
