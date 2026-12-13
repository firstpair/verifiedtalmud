import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:2:8. Jeremiah proposes the hearing-prayer blessing. Yose points to six additions for a public fast. The individual lacks them.
MODEL: Compare the community proposals with the final individual fallback. Treat the two slots as alternatives.
-/
namespace Talmud.NinevehPetitionSlot
open Catalog

def test (v : Person) (alternative publicFast hearing : Prop) := v=«rabbi-yirmeyah» ∧ (hearing ↔ ¬alternative ∨ ¬publicFast)

theorem criterion (p h : Prop) :
    test «rabbi-yirmeyah» False p h ∧ test «rabbi-yirmeyah» True p h ↔ ¬p ∧ h := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    (∀ h : Prop, test «rabbi-yirmeyah» False p h ↔ ¬test «rabbi-yirmeyah» True p h) ↔ p := by
  constructor
  · intro h
    have := h True
    simp [test] at * <;> grind
  · intro h t
    simp [test,h]

end Talmud.NinevehPetitionSlot
