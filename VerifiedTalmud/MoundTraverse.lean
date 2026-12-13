import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 22b:4-6. Rava answers the question on Rabbi Yehuda’s view even when traversal of a mound is inconvenient.
MODEL: Fix the requisite slope and other public-domain conditions. Compare the rejected convenience qualification against the reported answer.
-/
namespace Talmud.MoundTraverse
open Catalog

def test (v : Person) (authority : Person) (traffic : Prop) := v=«rava» ∧ authority=«rabbi-yehudah-b-ilai» ∧ traffic

theorem separation (p e : Prop) :
    (test «rava» «rabbi-yehudah-b-ilai» p ∧ ¬(p ∧ e)) ↔ p ∧ ¬e := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem diagnosis (p q e f : Prop) :
    ((test «rava» «rabbi-yehudah-b-ilai» p ↔ p ∧ e) ∧ (test «rava» «rabbi-yehudah-b-ilai» q ↔ q ∧ f)) ↔ ((p → e) ∧ (q → f)) := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.MoundTraverse
