import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 83a:9. Ḥiyya bar Yosef sets half payment for the intermediate load and full payment for the contrasting case.
MODEL: Aggregate independent losses using whole units with an exactly representable half share.
-/
namespace Talmud.SikkhraLoadSettlement
open Catalog

def test (v : Person) (middle full paid : Nat) := v=«rav-hiyya-b-yosef» ∧ 2*paid=middle+2*full

theorem criterion (m f p : Nat) (_h : test «rav-hiyya-b-yosef» m f p) :
    p≤m+f ∧ m+f-p=p-f := by
  simp [test] at * <;> grind

theorem boundary (m f p : Nat) (_h : test «rav-hiyya-b-yosef» m f p) (k : Nat) (_p : 2*k≤m) :
    test «rav-hiyya-b-yosef» (m-2*k) (f+2*k) (p+k) := by
  simp [test] at * <;> grind

end Talmud.SikkhraLoadSettlement
