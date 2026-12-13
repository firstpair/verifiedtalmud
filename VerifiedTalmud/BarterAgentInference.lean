import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 76a:12-14. Rav denies the divorce even upon arrival. The proposed inference tests reliance on the wife’s original delivery instruction.
MODEL: Assume that reliance together with delivery implies effectiveness unless an independent procedural defect intervenes. Test the inference without deciding agency law.
-/
namespace Talmud.BarterAgentInference
open Catalog

def test (v : Person) (arrives wife defect : Prop) := v=«rav» ∧ ¬(arrives ∧ wife ∧ ¬defect)

theorem eliminate (a w : Prop) (h : test «rav» a w False) (k : a) :
    ¬w ∧ ¬test «rav» a True False := by
  simp [test] at * <;> grind

theorem necessary (a d : Prop) :
    (test «rav» a False d ∧ ¬test «rav» a True d) ↔ a ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.BarterAgentInference
