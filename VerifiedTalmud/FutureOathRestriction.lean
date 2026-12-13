import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 21a:14. Rabbi Yishmael’s future-only principle distinguishes the offering from another consequence.
MODEL: Count otherwise qualifying inadvertent cases separately for past statements and future undertakings.
-/
namespace Talmud.FutureOathRestriction
open Catalog

def test (v : Person) (p f n : Nat) := v=«rabbi-yishmael-b-elisha» ∧ (n=f ∧ n≤p+f)

theorem criterion (p f n : Nat) (h : test «rabbi-yishmael-b-elisha» p f n) :
    p+f-n=p ∧ (n=p+f ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (p f n k : Nat) (h : test «rabbi-yishmael-b-elisha» p f n) (q : k≤p) :
    test «rabbi-yishmael-b-elisha» (p-k) (f+k) (n+k) ∧ (test «rabbi-yishmael-b-elisha» (p-k) (f+k) n ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.FutureOathRestriction
