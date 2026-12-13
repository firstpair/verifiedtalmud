import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 66a:16-18. Rabbi’s field rule uses six additional days after one or two days, seven after three. Rabbi Zeira reports seven clean days even for a drop.
MODEL: Compare uninterrupted cases of one to three days followed immediately by clean days. No practical ruling.
-/
namespace Talmud.FieldPrecaution
open Catalog

def test (v : Person) (seen : Nat) := seen+(if v=«rabi» ∧ seen≤2 then 6 else 7)

theorem difference (n : Nat) (h : 1≤n) (k : n≤3) :
    test «rav-zera» n-test «rabi» n=1 ↔ n=1 ∨ n=2 := by
  simp [test,«rabi»,«rav-zera»] at * <;> grind

theorem boundary (n : Nat) (k : n≤3) :
    test «rabi» n=test «rav-zera» n ↔ n=3 := by
  simp [test,«rabi»,«rav-zera»] at * <;> grind

end Talmud.FieldPrecaution
