import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 103a:11-13. Rabbi Ḥiyya bar Abba reports two and Rabbi Ammi proposes three. One explanation turns on concurrent applicability at emergence.
MODEL: Count independent instances under the proposed concurrence explanation only.
-/
namespace Talmud.ConcurrentGrounds
open Catalog

def test (v : Person) (ordinary disputed : Nat) := 2*ordinary+(if v=«rabbi-chiyya-b-abba» then 2*disputed else 3*disputed)

theorem excess (a b : Nat) :
    test «rabbi-ammi» a b-test «rabbi-chiyya-b-abba» a b=b := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-ammi»] at * <;> omega

theorem composition (a b c d : Nat) (h : test «rabbi-chiyya-b-abba» a b=test «rabbi-chiyya-b-abba» c d) :
    test «rabbi-ammi» a b=test «rabbi-ammi» c d ↔ a=c ∧ b=d := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-ammi»] at * <;> omega

end Talmud.ConcurrentGrounds
