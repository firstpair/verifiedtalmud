import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 33a:1. Rabbi Ḥiyya and bar Kappara are provisionally read as counting two versus one under Rabbi Yosei’s inclusive prohibition.
MODEL: Scale the proposed explanation to independent cases with a shared background count. No ruling on the later alternatives.
-/
namespace Talmud.InclusiveHypothesis
open Catalog

def test (v : Person) (base cases : Nat) := base+cases+(if v=«rabbi-chiyya» then cases else 0)

theorem recover (b n : Nat) :
    test «rabbi-chiyya» b n-test «bar-kappara» b n=n := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> omega

theorem identify (b n c m : Nat) (h : test «rabbi-chiyya» b n=test «rabbi-chiyya» c m) (k : test «bar-kappara» b n=test «bar-kappara» c m) :
    b=c ∧ n=m := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> omega

end Talmud.InclusiveHypothesis
