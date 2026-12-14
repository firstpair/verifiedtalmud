import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 22b:15-16. Rabbi Zeira connects limiting month announcements with deferral from Friday evening until after Sabbath.
MODEL: Let f be the nominal short-month evening and k its delay, one in the specified Sabbath case. The hypothetical regular long-month signal would be a day after f. Consider this isolated collision only, without supplying the continuation on the next side.
-/
namespace Talmud.DeferredBeaconAmbiguity
open Catalog

def test (v : Person) (l s : Prop) (f k d : Nat) := v=«rav-zera» ∧ ((s ∧ d=f+k ∨ ¬s ∧ l ∧ d=f+1))

theorem criterion (l : Prop) (f k d : Nat) :
    test «rav-zera» l True f k d ∧ test «rav-zera» l False f k d ↔ l ∧ k=1 ∧ d=f+1 := by
  simp [test] at * <;> grind

theorem boundary (l s : Prop) (f k d : Nat) (h : test «rav-zera» l s f k d) :
    (test «rav-zera» False s f k d ↔ s) ∧ (k=0 → (s ↔ d=f)) := by
  simp [test] at * <;> grind

end Talmud.DeferredBeaconAmbiguity
