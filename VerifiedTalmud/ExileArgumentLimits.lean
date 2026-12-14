import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 33a:5-6. The teaching associates several violations with exile and cites a distinct proof for idolatry.
MODEL: Treat idolatry and the remaining stated grounds as sufficient alternatives within the argument. This is not a claim that these exhaust historical causes.
-/
namespace Talmud.ExileArgumentLimits
open Catalog

def test (i o e : Prop) := (i ∨ o → e)

theorem criterion (i o e : Prop) (_h : test i o e) (q : ¬e) :
    ¬i ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (i o e : Prop) (_h : test i o e) (q : e) :
    test (¬i) o e ∧ test i (¬o) e := by
  simp [test] at * <;> grind

end Talmud.ExileArgumentLimits
