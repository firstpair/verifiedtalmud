import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 6a:5-6. The answer preserves Rav’s agreement with Rabbi Yehuda by using a destructive-act rationale under either physical account.
MODEL: Let p select the first account and a and b record the respective destructive characterizations. Test this route to exemption without making any medical claim.
-/
namespace Talmud.DestructiveAlternativeReply
open Catalog

def test (v w : Person) (p a b : Prop) := v=«rav» ∧ w=«rabbi-yehudah-b-ilai» ∧ (p ∧ a ∨ ¬p ∧ b)

theorem criterion (a b : Prop) :
    test «rav» «rabbi-yehudah-b-ilai» True a b ∧ test «rav» «rabbi-yehudah-b-ilai» False a b ↔ a ∧ b := by
  simp [test,«rav»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p a b : Prop) (h : test «rav» «rabbi-yehudah-b-ilai» p a b) :
    ¬test «rav» «rabbi-yehudah-b-ilai» (¬p) a b ↔ ¬(a ↔ b) := by
  simp [test,«rav»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DestructiveAlternativeReply
