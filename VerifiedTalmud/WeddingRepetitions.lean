import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 8a:10. Rav Ashi gives the complete series on the first day and later with new faces.
MODEL: Count one meal per day within the celebration. Track full series versus abbreviated occasions without counting individual blessings.
-/
namespace Talmud.WeddingRepetitions
open Catalog

def test (v : Person) (later fresh : Nat) := if v=«rav-ashi» then 1+min later fresh else 0

theorem missed (l f : Nat) :
    1+l-test «rav-ashi» l f=l-f ∧ (test «rav-ashi» l f=1+l ↔ l≤f) := by
  simp [test] at * <;> omega

theorem combined (a b x y : Nat) (h : x≤a) (k : y≤b) :
    test «rav-ashi» a x+test «rav-ashi» b y=test «rav-ashi» (a+b) (x+y)+1 := by
  simp [test] at * <;> omega

end Talmud.WeddingRepetitions
