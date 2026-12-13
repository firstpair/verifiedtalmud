import VerifiedTalmud.Catalog

namespace Talmud.PrimaryCases
open Catalog

/- SOURCE: Shevuot 5a:14–19.
MODELING: Rav Pappa counts liability alone here but includes exempt cases in Shabbat. Treat the extended enumeration as eight and the shorter as four, with the two outgoing cases liable. -/

def compatible (p : Person) (outgoing incoming exempt : Nat) :=
  p = «rav-pappa» ∧ outgoing+incoming=4 ∧ outgoing+incoming+exempt=8

theorem split (a b c : Nat) (h : compatible «rav-pappa» a b c) :
    c=4 ∧ (a=2 ↔ b=2) := by
  simp [compatible] at h
  omega

theorem underdetermined (b : Nat) :
    (∃ a c, compatible «rav-pappa» a b c) ↔ b ≤ 4 := by
  constructor
  · rintro ⟨a,c,h⟩
    simp [compatible] at h
    omega
  · intro h
    exact ⟨4-b,4,by simp [compatible]; omega⟩

theorem impossible (a c : Nat) (ha : a ≤ 2) : ¬compatible «rav-pappa» a 0 c := by
  simp [compatible]
  omega

end Talmud.PrimaryCases
