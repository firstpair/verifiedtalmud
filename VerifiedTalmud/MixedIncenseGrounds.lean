import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 53a:8. Ashi distinguishes entry with one complete offering from the independent defect of offering an incomplete one.
MODEL: Hold intent and actual entry fixed. Count complete and deficient portions actually brought and offered. Test each proposed ground separately.
-/
namespace Talmud.MixedIncenseGrounds
open Catalog

def test (v : Person) (entry : Prop) (complete deficient : Nat) := v=«rav-ashi» ∧ (entry ∧ complete=0 ∧ 0<deficient ∨ ¬entry ∧ 0<deficient)

theorem criterion (c d : Nat) :
    test «rav-ashi» False c d ∧ ¬test «rav-ashi» True c d ↔ 0<c ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (c d : Nat) :
    test «rav-ashi» True c d → test «rav-ashi» False (c+1) d ∧ ¬test «rav-ashi» True (c+1) d := by
  simp [test] at * <;> grind

end Talmud.MixedIncenseGrounds
