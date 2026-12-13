import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 95b:5. Rava’s question about a pomegranate opening meets his reported majority criterion.
MODEL: Test the two breakage thresholds on one integral scale as a conditional comparison before the resolution. Do not identify fruit size with a universal fraction.
-/
namespace Talmud.SealedVesselOpenings
open Catalog

def test (v : Person) (p h n : Nat) := v=«rava» ∧ (p≤h ∧ 2*h≤n)

theorem criterion (p h n : Nat) (q : test «rava» p h n) :
    2*p≤n ∧ test «rava» p p n ∧ ¬test «rava» p (n+1) n := by
  simp [test] at * <;> grind

theorem boundary (p n : Nat) :
    (∃ h, test «rava» p h n) ↔ 2*p≤n := by
  constructor
  · rintro ⟨h,a⟩
    exact (criterion p h n a).1
  · intro a
    exact ⟨p,rfl,Nat.le_refl p,a⟩

end Talmud.SealedVesselOpenings
