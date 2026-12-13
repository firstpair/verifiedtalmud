import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 57b:2-4. Rav Ḥisda cites Rebecca’s family asking for days or ten. The Gemara rejects a two-day reading and tests a month against a year.
MODEL: Assume the fallback is smaller. Use illustrative periods of 2, 30 and 365 days only, separating the verbal analogy from the ordering test.
-/
namespace Talmud.DaysFallback
open Catalog

def test (v : Person) (days : Nat) := v=«rav-chisda» ∧ 10<days

theorem eliminate (d : Nat) (h : d=2 ∨ d=30 ∨ d=365) :
    test «rav-chisda» d ↔ d=30 ∨ d=365 := by
  simp [test] at * <;> omega

theorem ambiguous :
    ∃ a b, test «rav-chisda» a ∧ test «rav-chisda» b ∧ a<b ∧ a=30 ∧ b=365 := by
  exact ⟨30,365,by simp [test]⟩

end Talmud.DaysFallback
