import VerifiedTalmud.Catalog
/-! 108b:12. In the raven’s argument compare loss of one from two with loss of one from seven. Use a numerical threshold of two survivors as necessary only. No claim about sex distribution or sufficiency for reproduction. -/
namespace Talmud.RavenObjection
open Catalog

def short (p : Person) (stock losses : Nat) :=
  p = «noah» ∧ stock - losses < 2
theorem threshold (n k : Nat) : short «noah» n k ↔ n ≤ k+1 := by simp [short]; omega
theorem contrast : short «noah» 2 1 ∧ ¬short «noah» 7 1 := by unfold short; decide
theorem range (k : Nat) : (short «noah» 2 k ∧ ¬short «noah» 7 k) ↔ 1 ≤ k ∧ k ≤ 5 := by
  rw [threshold,threshold]; omega
theorem preserve (k n : Nat) (h : ¬short «noah» n k) : ¬short «noah» (n+1) (k+1) := by
  rw [threshold] at h ⊢; omega

end Talmud.RavenObjection
