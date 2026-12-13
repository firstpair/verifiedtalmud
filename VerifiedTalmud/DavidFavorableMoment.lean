import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Makkot 2:6:10. Rabbi Yose ben Halafta’s teaching about times for prayer is illustrated by David’s request that his prayer coincide with a favorable time.
MODEL: For a timing illustration only, represent prayer by a positive interval from a to b and favor by a second interval from c to d. Interpret coincidence as at least one shared instant without claiming that favor is predictable.
-/
namespace Talmud.DavidFavorableMoment
open Catalog

def test (v w : Person) (a b c d : Nat) := v=«rabbi-yose-b-chalafta» ∧ w=«king-david» ∧ (max a c<min b d)

theorem criterion (a b c d : Nat) (h : a<b) (q : c<d) :
    test «rabbi-yose-b-chalafta» «king-david» a b c d ↔ ¬(b≤c ∨ d≤a) := by
  simp [test,«rabbi-yose-b-chalafta»,«king-david»] at * <;> grind

theorem boundary (a b c d k : Nat) (h : test «rabbi-yose-b-chalafta» «king-david» a b c d) :
    test «rabbi-yose-b-chalafta» «king-david» (a+k) (b+k) c d ↔ k<d-a := by
  simp [test,«rabbi-yose-b-chalafta»,«king-david»] at * <;> grind

end Talmud.DavidFavorableMoment
