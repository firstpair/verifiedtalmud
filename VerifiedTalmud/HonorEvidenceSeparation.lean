import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 10b:6. Rabbi Yohanan distinguishes deference to a sage from the sufficiency of testimony.
MODEL: Use one witness as sufficient on the stated issue. A separate deference condition may call for presentation without raising the evidentiary threshold.
-/
namespace Talmud.HonorEvidenceSeparation
open Catalog

def test (v : Person) (h : Prop) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (1≤n ∧ h)

theorem criterion (n : Nat) :
    test «rabbi-yochanan-b-napacha» True n ∧ ¬test «rabbi-yochanan-b-napacha» False n ↔ 0<n := by
  simp [test] at * <;> grind

theorem boundary (h : Prop) (n k : Nat) (p : 0<n) :
    test «rabbi-yochanan-b-napacha» h (n+k) ↔ test «rabbi-yochanan-b-napacha» h n := by
  simp [test] at * <;> grind

end Talmud.HonorEvidenceSeparation
