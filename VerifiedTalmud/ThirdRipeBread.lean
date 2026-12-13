import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:3:9. The grain discussion contrasts capacity for leavening with one-third ripeness and connects challah to Passover.
MODEL: Use a positive total and compare the two necessary tests. Do not disambiguate the tannaitic name by the later amora.
-/
namespace Talmud.ThirdRipeBread
open Catalog

def test (c : Prop) (r t : Nat) := c ∧ t≤3*r

theorem criterion (c : Prop) (r t : Nat) :
    c ∧ ¬test c r t ↔ c ∧ 3*r<t := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (r t : Nat) (q : test c r t) :
    test c r (t+1) ↔ t<3*r := by
  simp [test] at * <;> grind

end Talmud.ThirdRipeBread
