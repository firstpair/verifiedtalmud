import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 9b:9-11. Rabbi Abba bar Memel tests a conjunctive betrothal requirement and Abaye blocks the proposed exception.
MODEL: The target status requires betrothal with virginity. Under the hypothesis money and a further act are necessary. Only the exceptional form is proposed to preserve the status and Abaye excludes it with the intended husband.
-/
namespace Talmud.BetrothalDilemmaReply
open Catalog

def test (v w : Person) (m a e h : Prop) := v=«rebbi-abba-b-rebbi-mamal» ∧ w=«abaye» ∧ ((m ∧ a ∧ (a → e) ∧ (h → ¬e)))

theorem criterion (m a e h : Prop) (q : test «rebbi-abba-b-rebbi-mamal» «abaye» m a e h) :
    ¬h ∧ ¬test «rebbi-abba-b-rebbi-mamal» «abaye» m a e True := by
  simp [test,«rebbi-abba-b-rebbi-mamal»,«abaye»] at * <;> grind

theorem boundary (m a h : Prop) :
    test «rebbi-abba-b-rebbi-mamal» «abaye» m a True h ∨ test «rebbi-abba-b-rebbi-mamal» «abaye» m a False h ↔ m ∧ a ∧ ¬h := by
  simp [test,«rebbi-abba-b-rebbi-mamal»,«abaye»] at * <;> grind

end Talmud.BetrothalDilemmaReply
