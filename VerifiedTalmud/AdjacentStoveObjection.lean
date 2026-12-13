import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 37a:6-7. The adjacent stoves are offered as evidence for leaning a pot but elevation and air may distinguish the cases.
MODEL: The observed permission might follow either from tolerating lateral heat or from a special elevated position. Test how the special explanation affects the inference.
-/
namespace Talmud.AdjacentStoveObjection
open Catalog

def test (h a e : Prop) := h ∨ a ∧ e

theorem criterion (h a e : Prop) (q : test h a e) :
    ¬test h a False ↔ a ∧ e ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (a e : Prop) :
    (test False a e ↔ test True a e) ↔ a ∧ e := by
  simp [test] at * <;> grind

end Talmud.AdjacentStoveObjection
