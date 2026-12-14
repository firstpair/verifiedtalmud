import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 6b:8. Rabbi counts a complete year by 365 days even in an intercalated year.
MODEL: Count elapsed whole days to the third festival and to the inquiry on the same scale. Test for an interval after a complete year but before that festival.
-/
namespace Talmud.SolarYearFestivalLag
open Catalog

def test (v : Person) (f t : Nat) := v=«rabi» ∧ (365≤t ∧ t<f)

theorem criterion (f : Nat) :
    (∃ t : Nat, test «rabi» f t) ↔ 365<f := by
  constructor
  · rintro ⟨t,h⟩
    grind [test]
  · intro h
    exact ⟨365,by grind [test]⟩

theorem boundary (f t k : Nat) (h : test «rabi» f t) :
    test «rabi» f (t+k) ↔ k<f-t := by
  simp [test] at * <;> grind

end Talmud.SolarYearFestivalLag
