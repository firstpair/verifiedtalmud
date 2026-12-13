import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 24b:10. Rami bar Yeḥezkel reports full payment in the rooster example. Rav Yosef reports half payment for the other animals.
MODEL: Compare compensation on equal valuations in doubled units, without generalizing beyond the stated examples.
-/
namespace Talmud.AcousticDamageShares
open Catalog

def test (v : Person) (loss units : Nat) := (v=«rami-b-yechezkel» ∧ units=2*loss) ∨ (v=«rav-yosef-b-chiyya» ∧ units=loss)

theorem criterion (l a b : Nat) (h : test «rami-b-yechezkel» l a) (k : test «rav-yosef-b-chiyya» l b) :
    a-b=l ∧ (a=b ↔ l=0) := by
  simp [test,«rami-b-yechezkel»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (x y a b : Nat) (h : test «rami-b-yechezkel» x a) (k : test «rav-yosef-b-chiyya» y b) :
    b>a ↔ y>2*x := by
  simp [test,«rami-b-yechezkel»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.AcousticDamageShares
