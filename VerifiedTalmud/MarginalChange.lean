import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 94b:3-4. Rav Sheshet requires present change, while Rav Naḥman counts a step making one more removal decisive.
MODEL: Compare two and three initial units, with threshold two, in hairs or half-olive units. No extrapolation to large remains.
-/
namespace Talmud.MarginalChange
open Catalog

def test (v : Person) (start : Nat) := 2≤start ∧ start≤3 ∧ (start-1<2 ∨ (v=«rav-nachman-b-yaakov» ∧ start-2<2))

theorem timing (n : Nat) :
    (test «rav-nachman-b-yaakov» n ∧ ¬test «rav-sheshet» n) ↔ n=3 := by
  simp [test,«rav-sheshet»,«rav-nachman-b-yaakov»] at * <;> omega

theorem second (n : Nat) (h : 2≤n) (k : n≤3) :
    test «rav-nachman-b-yaakov» n ↔ test «rav-sheshet» n ∨ test «rav-sheshet» (n-1) := by
  simp [test,«rav-sheshet»,«rav-nachman-b-yaakov»] at * <;> omega

end Talmud.MarginalChange
