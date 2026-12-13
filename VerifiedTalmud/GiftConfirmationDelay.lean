import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:2:4. Rav tells his attendant to give promptly to a poor recipient but consult again for a wealthy one.
MODEL: Use elapsed time from instruction and model the rich case only up to the prerequisite of renewed consultation. No assumption about the earlier vow distinction.
-/
namespace Talmud.GiftConfirmationDelay
open Catalog

def test (v : Person) (p : Prop) (c t : Nat) := v=«rav» ∧ ((p ∧ t=0 ∨ ¬p ∧ c≤t))

theorem criterion (c t : Nat) :
    test «rav» True c t ∧ test «rav» False c t ↔ c=0 ∧ t=0 := by
  simp [test] at * <;> grind

theorem boundary (c t : Nat) (h : 0<t) :
    (test «rav» False c t ∧ ¬test «rav» True c t ↔ c≤t) := by
  simp [test] at * <;> grind

end Talmud.GiftConfirmationDelay
