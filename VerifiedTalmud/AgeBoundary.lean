import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 151b:16. Rav Naḥman contrasts improvement before forty with maintenance afterward.
MODEL: Treat forty as the first later year. Model the ancient statement alone, not a medical effect.
-/
namespace Talmud.AgeBoundary
open Catalog

def test (v : Person) (age : Nat) := v=«rav-nachman-b-yaakov» ∧ age<40

theorem window (a n : Nat) :
    (test «rav-nachman-b-yaakov» a ∧ ¬test «rav-nachman-b-yaakov» (a+n)) ↔ a<40 ∧ 40-a≤n := by
  simp [test] at * <;> omega

theorem first (a n : Nat) (h : test «rav-nachman-b-yaakov» a) :
    (test «rav-nachman-b-yaakov» (a+n) ∧ ¬test «rav-nachman-b-yaakov» (a+n+1)) ↔ n=39-a := by
  simp [test] at * <;> omega

end Talmud.AgeBoundary
