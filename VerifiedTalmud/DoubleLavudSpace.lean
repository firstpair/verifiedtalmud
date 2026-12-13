import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 16b:9-10. Rav Ḥisda reports Avimi’s hanging mat, closing two gaps strictly below three.
MODEL: Divide each handbreadth into n units for measuring the mat, and allow half-units for its placement in a ten-handbreadth opening. The arbitrary positive denominator captures rational lengths.
-/
namespace Talmud.DoubleLavudSpace
open Catalog

def spans (reporter : Person) (n mat below : Nat) :=
  reporter = «rav-chisda» ∧ below+2*mat ≤ 20*n ∧ below < 6*n ∧ 20*n < below+2*mat+6*n

theorem range (n m : Nat) :
    (∃ b, spans «rav-chisda» n m b) ↔ 4*n < m ∧ m ≤ 10*n := by
  constructor
  · rintro ⟨b,h⟩; unfold spans at h; omega
  · intro h; exact ⟨10*n-m,rfl,by omega,by omega,by omega⟩

theorem center (n m b : Nat) (h : spans «rav-chisda» n m b) (k : m ≤ 4*n+1) :
    m=4*n+1 ∧ b=6*n-1 ∧ 20*n-(2*m+b)=b := by
  unfold spans at h; omega

theorem precision (n : Nat) (h : 0<n) :
    spans «rav-chisda» n (4*n+1) (6*n-1) ∧ ¬ ∃ a, spans «rav-chisda» n (4*n+1) (2*a) := by
  constructor
  · exact ⟨rfl,by omega,by omega,by omega⟩
  · rintro ⟨a,k⟩; unfold spans at k; omega

end Talmud.DoubleLavudSpace
