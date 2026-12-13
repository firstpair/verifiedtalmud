import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:4:15. Rabbi Yohanan’s presumption at lema’an follows the rule to return to the first of two uncertain writing passages.
MODEL: Use positive reading indices a and b for the two possible omissions. Without the presumption a safe restart must cover both. With the presumption allow proceeding beyond both on this particular doubt only.
-/
namespace Talmud.WritingPassageRecovery
open Catalog

def test (v : Person) (p : Prop) (a b r : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (a<b ∧ (¬p → r≤a ∧ r≤b))

theorem criterion (a b : Nat) (h : a<b) (r : Nat) :
    test «rabbi-yochanan-b-napacha» False a b r ↔ r≤a := by
  simp [test] at * <;> grind

theorem boundary (a b r : Nat) (h : b<r) :
    test «rabbi-yochanan-b-napacha» True a b r ∧ ¬test «rabbi-yochanan-b-napacha» False a b r ↔ a<b := by
  simp [test] at * <;> grind

end Talmud.WritingPassageRecovery
