import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29b:14-15. Rav Huna adopts the request for each person’s sustenance.
MODEL: Test the difference between aggregate and individual sufficiency with two recipients and no surplus.
-/
namespace Talmud.PrayerIndividualShares
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rav-huna» ∧ (a≤x ∧ b≤y)

theorem criterion (a b x y : Nat) (h : x+y=a+b) :
    test «rav-huna» a b x y ↔ x=a ∧ y=b := by
  simp [test] at * <;> grind

theorem boundary (a b x y k : Nat) (h : x+k=a) (q : y=b+k) :
    test «rav-huna» a b x y ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.PrayerIndividualShares
