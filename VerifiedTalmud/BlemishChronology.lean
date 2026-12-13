import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 33a:10-13. Rabbi Yoḥanan defends the altar clause by limiting redemption after death to a blemish present from the outset.
MODEL: Compare the timing restriction with mere presence by death. Order events on one scale.
-/
namespace Talmud.BlemishChronology
open Catalog

def test (v : Person) (c b d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ b≤c ∧ c≤d

theorem distinguish (c b d : Nat) (h : c≤d) :
    (b≤d ∧ ¬test «rabbi-yochanan-b-napacha» c b d) ↔ c<b ∧ b≤d := by
  simp [test] at * <;> omega

theorem delay (c b d n : Nat) (h : test «rabbi-yochanan-b-napacha» c b d) :
    test «rabbi-yochanan-b-napacha» (c+n) b d ↔ n≤d-c := by
  simp [test] at * <;> omega

end Talmud.BlemishChronology
