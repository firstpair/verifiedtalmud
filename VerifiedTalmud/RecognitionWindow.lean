import VerifiedTalmud.Catalog

namespace Talmud.RecognitionWindow
open Catalog
set_option autoImplicit false

/- Interpret variable circumstances as different inclusive limits.
   Nothing in the objection supplies numerical limits. -/
def variableWindow (p : Person) (limits : Nat → Nat) :=
  p = «rabbi-yehudah-b-bava» ∧ ∃ a b, limits a ≠ limits b

theorem disagreement (f : Nat → Nat) (h : variableWindow «rabbi-yehudah-b-bava» f)
    (fixed : Nat) :
    ∃ context day, ¬ (day ≤ f context ↔ day ≤ fixed) := by
  obtain ⟨a,b,hab⟩ := h.2
  by_cases ha : f a = fixed
  · exact ⟨b,min (f b) fixed + 1,by omega⟩
  · exact ⟨a,min (f a) fixed + 1,by omega⟩

theorem direction_open :
    (∃ f, variableWindow «rabbi-yehudah-b-bava» f ∧ ∀ c, f c ≤ 3) ∧
    (∃ f, variableWindow «rabbi-yehudah-b-bava» f ∧ ∀ c, 3 ≤ f c) := by
  exact ⟨⟨fun c => min (2+c) 3,⟨rfl,0,1,by decide⟩,fun c => by dsimp; omega⟩,
    ⟨fun c => 3+c,⟨rfl,0,1,by decide⟩,fun c => by dsimp; omega⟩⟩

end Talmud.RecognitionWindow
