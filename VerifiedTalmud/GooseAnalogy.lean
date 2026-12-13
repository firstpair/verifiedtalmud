import VerifiedTalmud.Catalog

namespace Talmud.GooseAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:4:7.
MODELING: The land pair is explicitly reported in Samuel’s name. The conclusion for the sea pair follows by a proposed comparison. The transmitted content associated with Judah ben Pazi is expressly unknown, and is not filled in. -/

def argument (p : Person) (land sea monotone : Prop) :=
  p=«shmuel-(amora)» ∧ land ∧ (monotone → land → sea)

theorem entails (m : Prop) :
    (∀ s, argument «shmuel-(amora)» True s m → s) ↔ m := by
  constructor
  · intro h
    have e := h False
    simp [argument] at e
    exact e
  · unfold argument
    grind

theorem openReading (m : Prop) :
    (argument «shmuel-(amora)» True True m ∧ argument «shmuel-(amora)» True False m) ↔ ¬m := by
  simp [argument]

end Talmud.GooseAnalogy
