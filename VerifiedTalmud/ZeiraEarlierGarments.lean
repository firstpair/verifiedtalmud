import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 29b:9-11. Rabbi Zeira tests continuous significance by the different treatment of earlier involvement.
MODEL: Consider only participants strictly before or after disqualification. In the later ritual stage and the proposed extension to the initial stage earlier involvement counts. Compare this with the actual blanket exemption in the initial stage.
-/
namespace Talmud.ZeiraEarlierGarments
open Catalog

def test (v : Person) (l p : Prop) (i t : Nat) := v=«rav-zera» ∧ (i<t ∧ (l ∨ p))

theorem criterion (l : Prop) (i t : Nat) :
    test «rav-zera» l True i t ∧ ¬test «rav-zera» l False i t ↔ ¬l ∧ i<t := by
  simp [test] at * <;> grind

theorem boundary (i t k : Nat) (p : test «rav-zera» False True i t) :
    test «rav-zera» True False (i+k) t ↔ k<t-i := by
  simp [test] at * <;> grind

end Talmud.ZeiraEarlierGarments
