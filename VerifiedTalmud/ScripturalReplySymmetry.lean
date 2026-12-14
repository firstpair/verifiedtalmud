import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:8:7. Rabbi Yishmael answers a blessing and a curse alike by referring both to a previously stated response.
MODEL: Use two exclusive polarities with a single reply form. A positive outcome denotes a blessing on the speaker. No general ruling on answering Amen is inferred.
-/
namespace Talmud.ScripturalReplySymmetry
open Catalog

def test (v : Person) (b r p : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (r ∧ (b ↔ p))

theorem criterion (b r p c q : Prop) (h : test «rabbi-yishmael-b-elisha» b r p) (k : test «rabbi-yishmael-b-elisha» c r q) :
    (¬(p ↔ q)) ↔ ¬(b ↔ c) := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) :
    (∃ p, test «rabbi-yishmael-b-elisha» True r p ∧ test «rabbi-yishmael-b-elisha» False r p) ↔ False := by
  simp [test] at * <;> grind

end Talmud.ScripturalReplySymmetry
