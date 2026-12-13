import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 76a:5. Shmuel as reported by Rav Yehuda puts proof of life at the cow’s transfer on the donkey’s owner.
MODEL: Use the initial report only. A reliable observation guarantees earlier life, with no revival and a later known death.
-/
namespace Talmud.ExchangeProofWindow
open Catalog

def test (v : Person) (pull seen death : Nat) := v=«shmuel-(amora)» ∧ pull≤seen ∧ seen<death

theorem bounds (p s d : Nat) (h : test «shmuel-(amora)» p s d) :
    p+1≤d ∧ s-p≤d-p-1 := by
  simp [test] at * <;> omega

theorem loss (p s d t : Nat) (h : test «shmuel-(amora)» p s d) :
    ¬test «shmuel-(amora)» (p+t) s d ↔ t>s-p := by
  simp [test] at * <;> omega

end Talmud.ExchangeProofWindow
