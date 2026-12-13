import VerifiedTalmud.Catalog

namespace Talmud.CoalsIntent
open Catalog

/- SOURCE: Keritot 20b:3–4.
MODELING: Rav Ashi counts the intended labor and one disputed consequence. Restrict the comparison to this incident. Rava’s alternative concerns order and does not entail unintended ignition. -/

def total (interpreter authority : Person) (intended : Bool) (n : Nat) :=
  interpreter = «rav-ashi» ∧
  ((authority = «shimon-bar-yochai» ∧ n = if intended then 2 else 1) ∨
   (authority = «rabbi-yehudah-b-ilai» ∧ n = 2))

theorem lostCount (intent : Bool) (x y : Nat)
    (a : total «rav-ashi» «shimon-bar-yochai» intent x)
    (b : total «rav-ashi» «rabbi-yehudah-b-ilai» intent y) :
    (x < y ↔ intent = false) ∧ y ≤ x+1 := by
  have h : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [total,h,Ne.symm h] at a b
  cases intent <;> simp_all

theorem identification (p : Person) (h : total «rav-ashi» p false 1) :
    p = «shimon-bar-yochai» := by
  simp [total] at h
  exact h

end Talmud.CoalsIntent
