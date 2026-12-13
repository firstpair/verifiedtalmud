import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 33b:12-14. Rabbi Yoshiah of Usha instructs five elders to hide rather than merely disperse.
MODEL: Model a cancellation attempt given the number reachable. Absence may suffice on one view. Otherwise reaching a single elder or the whole group is required. Assume dispersal leaves one reachable and hiding none.
-/
namespace Talmud.UshaConcealmentInference
open Catalog

def test (v : Person) (a f : Prop) (r : Nat) := v=«rabbi-yoshiah-from-usha» ∧ (a ∨ (f ∧ 5≤r) ∨ (¬f ∧ 1≤r))

theorem criterion (a f : Prop) :
    (¬test «rabbi-yoshiah-from-usha» a f 0 ∧ test «rabbi-yoshiah-from-usha» a f 1) ↔ ¬a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (a f : Prop) :
    (test «rabbi-yoshiah-from-usha» a f 0 ↔ test «rabbi-yoshiah-from-usha» a f 1) ↔ a ∨ f := by
  simp [test] at * <;> grind

end Talmud.UshaConcealmentInference
