import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77b:10. Rabbi Hanina bar Pappa receives thirty days for review before the return visit.
MODEL: Take the two appearances as instants thirty whole days apart, with each study day represented by its starting point. No pace of study is assumed.
-/
namespace Talmud.HaninaReviewInterval
open Catalog

def test (v : Person) (r s t : Nat) := v=«rabbi-hanina-b-pappa» ∧ (t=r+30 ∧ r≤s ∧ s<t)

theorem criterion (r s t : Nat) (h : test «rabbi-hanina-b-pappa» r s t) :
    (s-r)+(t-s)=30 ∧ 1≤t-s ∧ s-r≤29 := by
  simp [test] at * <;> grind

theorem boundary (r s t k : Nat) (h : test «rabbi-hanina-b-pappa» r s t) :
    test «rabbi-hanina-b-pappa» r (s+k) t ↔ k+(s-r)<30 := by
  simp [test] at * <;> grind

end Talmud.HaninaReviewInterval
