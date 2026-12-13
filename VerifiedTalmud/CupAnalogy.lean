import VerifiedTalmud.Catalog

namespace Talmud.CupAnalogy
open Catalog

/- SOURCE: Gittin 90a:15–17.
MODELING: Use the three food analogies in Meir’s report, with the first ascribed to Pappos. Observe whether the fly is discarded and whether the drink or food is consumed. Do not derive prescriptions for personal relationships. -/

def possible (speaker : Person) (discard consume : Prop) :=
  speaker = «rabbi-meir» ∧ ((discard ∧ ¬consume) ∨ (discard ∧ consume) ∨ (¬discard ∧ consume))
def first (subject : Person) (d c : Prop) :=
  subject = «pappos-b-yehuda» ∧ d ∧ ¬c

theorem identifies (d c : Prop) (h : possible «rabbi-meir» d c) :
    first «pappos-b-yehuda» d c ↔ ¬c := by
  unfold possible at h
  unfold first
  grind

theorem discardAlone :
    ¬∃ f : Prop → Prop, ∀ d c, possible «rabbi-meir» d c → (f d ↔ first «pappos-b-yehuda» d c) := by
  rintro ⟨f,h⟩
  have a := h True False (by simp [possible])
  have b := h True True (by simp [possible])
  simp [first] at a b
  contradiction

end Talmud.CupAnalogy
