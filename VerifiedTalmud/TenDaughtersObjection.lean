import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 68a:18. The objection to Rabbi’s tenth imagines ten daughters and a son.
MODEL: Take equal tenths of the unchanged original estate, exactly the challenged assumption. No claim about the subsequent resolution.
-/
namespace Talmud.TenDaughtersObjection
open Catalog

def test (v : Person) (t r n : Nat) := v=«rabi» ∧ (r+n*t=10*t)

theorem criterion (t r : Nat) :
    test «rabi» t r 10 ↔ r=0 := by
  simp [test] at * <;> grind

theorem boundary (t r n : Nat) (h : test «rabi» t r n) (q : 0<t) :
    (r=0 ↔ n=10) ∧ n≤10 := by
  simp [test] at *
  have he : n*t≤10*t := by omega
  have hn := Nat.le_of_mul_le_mul_right he q
  constructor
  · constructor
    · intro hz
      apply Nat.eq_of_mul_eq_mul_right q
      omega
    · intro hz
      subst n
      omega
  · exact hn

end Talmud.TenDaughtersObjection
