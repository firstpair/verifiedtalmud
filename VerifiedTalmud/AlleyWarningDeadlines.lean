import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 68b:16-17. The incident of Rabban Gamliel has one warning keyed to another resident’s action and Rabbi Judah’s version keyed to dark.
MODEL: Compare strict deadlines assuming the action occurs no earlier than dark. Keep the versions distinct without resolving which speaker addressed the household.
-/
namespace Talmud.AlleyWarningDeadlines
open Catalog

def test (v : Person) (d a t : Nat) := d≤a ∧ (v=«rabban-gamliel» ∧ t<a ∨ v=«rabbi-yehudah-b-ilai» ∧ t<d)

theorem criterion (d a t : Nat) :
    test «rabban-gamliel» d a t ∧ ¬test «rabbi-yehudah-b-ilai» d a t ↔ d≤t ∧ t<a := by
  simp [test,«rabban-gamliel»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d a t : Nat) (q : test «rabbi-yehudah-b-ilai» d a t) :
    test «rabban-gamliel» d a t ∧ a-t=(d-t)+(a-d) := by
  simp [test,«rabban-gamliel»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.AlleyWarningDeadlines
