import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:8-10. Rabbi Yishmael son of Rabbi Yose’s decision leads to half payment before Rabbi Hiyya refuses the balance without reopening the first award.
MODEL: Model a divisible claim of twice a half unit. Compare net payment after both hearings with either single rationale applied throughout, assuming no other evidence.
-/
namespace Talmud.HeirsHalfPayment
open Catalog

def test (v w : Person) (h p r : Nat) := v=«rabbi-yishmael-b-yose» ∧ w=«rabbi-chiyya» ∧ (p=h ∧ r=2*h-p)

theorem criterion (h p r : Nat) (q : test «rabbi-yishmael-b-yose» «rabbi-chiyya» h p r) :
    p=r ∧ p+r=2*h := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-chiyya»] at * <;> grind

theorem boundary (h p r : Nat) (q : test «rabbi-yishmael-b-yose» «rabbi-chiyya» h p r) :
    (0<p ∧ p<2*h) ↔ h>0 := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-chiyya»] at * <;> grind

end Talmud.HeirsHalfPayment
