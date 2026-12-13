import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:3:2. In Rabbi Ḥiyya’s case between two non-Jewish owners the owner of the offending bull owes full damages irrespective of its status, even under the stated choice of forum.
MODEL: In half-units, aggregate losses to the same claimant with no collection limits. Restrict the report to this second case.
-/
namespace Talmud.ForeignAssessment
open Catalog

def test (v : Person) (ordinary forewarned due : Nat) := v=«rabbi-chiyya» ∧ due=2*ordinary+2*forewarned

theorem shift (a b d k : Nat) (h : test «rabbi-chiyya» a b d) :
    test «rabbi-chiyya» (a-k) (b+k) d ↔ k≤a := by
  simp [test] at * <;> omega

theorem contrast (a b d : Nat) (h : test «rabbi-chiyya» a b d) :
    d-(a+2*b)=a ∧ (d=a+2*b ↔ a=0) := by
  simp [test] at * <;> omega

end Talmud.ForeignAssessment
