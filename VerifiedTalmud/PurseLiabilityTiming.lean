import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 31a:5. Rav Bivi bar Abaye’s objection distinguishes earlier acquisition liability from simultaneous liability.
MODEL: Isolate the chronology of the purse examples in the objection, not the ensuing resolution. Compare acquisition with the distinct Sabbath event.
-/
namespace Talmud.PurseLiabilityTiming
open Catalog

def test (v : Person) (a s d : Nat) := v=«rav-bivi-b-abaye» ∧ (s=a+d)

theorem criterion (a s d : Nat) (h : test «rav-bivi-b-abaye» a s d) :
    (0<d ↔ a<s) ∧ (d=0 ↔ s=a) := by
  simp [test] at * <;> grind

theorem boundary (a s d : Nat) (h : test «rav-bivi-b-abaye» a s d) (k : Nat) :
    test «rav-bivi-b-abaye» (a+k) s 0 ↔ k=d := by
  simp [test] at * <;> grind

end Talmud.PurseLiabilityTiming
