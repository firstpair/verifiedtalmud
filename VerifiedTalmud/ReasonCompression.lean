import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 34a:11. Rabbi Yoḥanan counts two judges giving one reason from two verses as one.
MODEL: Count disjoint duplicate pairs in a single bloc with all other reasons independent. Hold the opposing bloc fixed.
-/
namespace Talmud.ReasonCompression
open Catalog

def test (v : Person) (singles pairs : Nat) := singles+(if v=«rabbi-yochanan-b-napacha» then pairs else pairs+pairs)

theorem swing (s p b : Nat) :
    (b<s+2*p ∧ test «rabbi-yochanan-b-napacha» s p≤b) ↔ s+p≤b ∧ b-(s+p)<p := by
  simp [test] at * <;> omega

theorem tie (s p b : Nat) (h : b=test «rabbi-yochanan-b-napacha» s p) :
    s+2*p-b=p := by
  simp [test] at * <;> omega

end Talmud.ReasonCompression
