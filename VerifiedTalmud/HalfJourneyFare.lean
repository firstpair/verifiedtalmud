import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 79a:4. Rabbah bar Rav Huna reports Rav’s half-fare assessment.
MODEL: Assume divisible fare and distinguish paid service from hypothetical replacement cost. Count no monetary offset for grievance.
-/
namespace Talmud.HalfJourneyFare
open Catalog

def test (v w : Person) (f p : Nat) := v=«rabbah-b-rav-huna» ∧ w=«rav» ∧ (f=p+p)

theorem criterion (f p c : Nat) (h : test «rabbah-b-rav-huna» «rav» f p) :
    (p+c≤f ↔ c≤p) ∧ (f<p+c ↔ p<c) := by
  simp [test,«rabbah-b-rav-huna»,«rav»] at * <;> grind

theorem boundary (f p c : Nat) (h : test «rabbah-b-rav-huna» «rav» f p) :
    (p+c)-f=c-p ∧ f-(p+c)=p-c := by
  simp [test,«rabbah-b-rav-huna»,«rav»] at * <;> grind

end Talmud.HalfJourneyFare
