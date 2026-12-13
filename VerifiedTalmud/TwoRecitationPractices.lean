import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:6:4-5. The question before Aḥiyya son of Zeira contrasts starting without finishing with finishing if one started.
MODEL: Test the two accounts of his father’s practice. Use a strict local pattern and a conditional obligation elsewhere, with finishing presupposing a start. No answer assigned to Aḥiyya.
-/
namespace Talmud.TwoRecitationPractices
open Catalog

def test (v : Person) (here start finish : Prop) := v=«rebbi-ahiyya-b-rebbi-zeira» ∧ ((here ∧ start ∧ ¬finish) ∨ (¬here ∧ (start ↔ finish)))

theorem criterion (s f : Prop) :
    (test «rebbi-ahiyya-b-rebbi-zeira» True s f ∨ test «rebbi-ahiyya-b-rebbi-zeira» False s f) ↔ (f → s) := by
  simp [test] at * <;> grind

theorem boundary (s f : Prop) (h : s) :
    (test «rebbi-ahiyya-b-rebbi-zeira» False s f ↔ ¬test «rebbi-ahiyya-b-rebbi-zeira» True s f) ∧ ¬test «rebbi-ahiyya-b-rebbi-zeira» True s True := by
  simp [test] at * <;> grind

end Talmud.TwoRecitationPractices
