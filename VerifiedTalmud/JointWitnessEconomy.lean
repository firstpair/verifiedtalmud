import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:2:5. The bride and groom each contribute a witness and the two select a shared third witness.
MODEL: Assume distinct witnesses within each pair, exactly two credits per side and no mutual admission.
-/
namespace Talmud.JointWitnessEconomy
open Catalog

def test (g b s : Nat) := g+s=2 ∧ b+s=2

theorem criterion (g b s : Nat) (h : test g b s) :
    g=b ∧ g+b+s=4-s := by
  simp [test] at * <;> grind

theorem boundary (g b s : Nat) (h : test g b s) :
    g+b+s=3 ↔ g=1 ∧ b=1 ∧ s=1 := by
  simp [test] at * <;> grind

end Talmud.JointWitnessEconomy
