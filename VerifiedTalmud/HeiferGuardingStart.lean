import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 24a:6-7. Rabbi Eliezer’s birth supervision is challenged by Rava’s prenatal principle.
MODEL: Compare uninterrupted oversight starting at s or earlier than the respective deadline. Isolate the chronology, not acquisition rules or the vendor’s identity.
-/
namespace Talmud.HeiferGuardingStart
open Catalog

def test (v : Person) (c b s : Nat) := c≤b ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ s≤b ∨ v=«rava» ∧ s≤c)

theorem criterion (c b s : Nat) :
    test «rabbi-eliezer-b-hyrcanus» c b s ∧ ¬test «rava» c b s ↔ c<s ∧ s≤b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rava»] at * <;> grind

theorem boundary (c b s n : Nat) (h : test «rabbi-eliezer-b-hyrcanus» c b s) :
    test «rava» c b (s-n) ↔ s-c≤n := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rava»] at * <;> grind

end Talmud.HeiferGuardingStart
