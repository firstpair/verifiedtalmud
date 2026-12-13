import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:11:2. The report in Rav Hisda's name distinguishes actual shadow and secondary shadow. The following test asks whether the tree could touch the point if it fell.
MODEL: Only shaded points on a ray, with integral distance and fixed fall reach. No geometric assertion about the sun.
-/
namespace Talmud.ShadowReach
open Catalog

def secondary (v : Person) (reach shade distance : Nat) :=
  v = «rav-chisda» ∧ distance ≤ shade ∧ reach < distance

theorem existsSecondary (r s : Nat) :
    (∃ d, secondary «rav-chisda» r s d) ↔ r < s := by
  constructor
  · rintro ⟨d,h⟩
    unfold secondary at h
    omega
  · exact fun h => ⟨r+1,rfl,by omega,by omega⟩

theorem boundary (r s d : Nat) :
    (secondary «rav-chisda» r s (d+1) ∧ ¬ secondary «rav-chisda» r s d)
    ↔ d = r ∧ r < s := by
  simp [secondary]
  omega

theorem monotone (r s d r' s' : Nat) (h : secondary «rav-chisda» r s d)
    (a : r' ≤ r) (b : s ≤ s') : secondary «rav-chisda» r' s' d := by
  simp [secondary] at *
  omega

end Talmud.ShadowReach
