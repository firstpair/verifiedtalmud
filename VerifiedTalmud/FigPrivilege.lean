import VerifiedTalmud.Catalog

namespace Talmud.FigPrivilege
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 3:1:1–3.
MODELING: Only the owner and children in the courtyard. The proposed alignment with Meir is tested, not adopted. Ulla’s patronymic is spelled with רבי in the text. -/

def contrast (p via : Person) (owner children : Prop) :=
  (p = «rav» ∧ ¬ owner ∧ children) ∨
  (p = «rabbi-elazar-b-pedat» ∧ via = «ulla-bar-yishmael» ∧ owner ∧ children)

theorem ravCase (via : Person) (o c : Prop) :
    contrast «rav» via o c ↔ ¬ o ∧ c := by
  have e : «rav» ≠ «rabbi-elazar-b-pedat» := by decide
  simp [contrast,e]

theorem discern (o c : Prop) :
    contrast «rabbi-elazar-b-pedat» «ulla-bar-yishmael» o c ↔ o ∧ c := by
  have e : «rabbi-elazar-b-pedat» ≠ «rav» := by decide
  simp [contrast,e]

theorem cannotClassify {o c : Prop} {v : Person} (h : contrast «rav» v o c) :
    ¬ (o ↔ c) ∧ ¬ (¬ o ∧ ¬ c) := by
  obtain ⟨a,b⟩ := (ravCase _ _ _).mp h
  exact ⟨fun e => a (e.mpr b),fun e => e.2 b⟩

end Talmud.FigPrivilege
