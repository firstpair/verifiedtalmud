import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 30a:1-2. The Gemara distinguishes permission in danger from exemption despite prohibition in a different teaching.
MODEL: Only extinguishing so an ill person can sleep. Encode absence of liability separately from permission.
-/
namespace Talmud.LampExemption
open Catalog

def test (v : Person) (danger : Prop) := danger ∨ v=«shimon-bar-yochai»

theorem contrast (d : Prop) :
    (test «shimon-bar-yochai» d ∧ ¬test «rabbi-yehudah-b-ilai» d) ↔ ¬d := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem identify (v : Person) (_h : v=«rabbi-yehudah-b-ilai» ∨ v=«shimon-bar-yochai») (d : Prop) (e : test v d) :
    (¬d ↔ v=«shimon-bar-yochai» ∧ ¬test «rabbi-yehudah-b-ilai» d) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LampExemption
