import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:7:8. Hezekiah’s rending at Rabshakeh’s words is compared with Rabbi Hoshaiah’s inclusive teaching.
MODEL: Leave Rabshakeh’s identity open. The historical argument is taken to cover a gentile speaker if Rabshakeh is read as one. The independent teaching covers either speaker regardless.
-/
namespace Talmud.RabshakehPrecedentScope
open Catalog

def test (v w : Person) (g s b : Prop) := v=«hezekiah» ∧ w=«rabshakeh» ∧ (¬s ∨ g ∨ b)

theorem criterion (g s : Prop) :
    test «hezekiah» «rabshakeh» g s True ∧ ¬test «hezekiah» «rabshakeh» g s False ↔ s ∧ ¬g := by
  simp [test,«hezekiah»,«rabshakeh»] at * <;> grind

theorem boundary (s b : Prop) :
    test «hezekiah» «rabshakeh» False s b ∧ test «hezekiah» «rabshakeh» True s b ↔ ¬s ∨ b := by
  simp [test,«hezekiah»,«rabshakeh»] at * <;> grind

end Talmud.RabshakehPrecedentScope
