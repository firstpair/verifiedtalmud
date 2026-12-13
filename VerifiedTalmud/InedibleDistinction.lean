import VerifiedTalmud.Catalog

namespace Talmud.InedibleDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:4:1.
MODELING: Restrict the oath test to the described inedible and forbidden cases, assuming an otherwise covered food. The conditional vow example is a separate statement, not a quotation in Simeon’s name. -/

def liable (p : Option Person) (edible forbidden : Prop) :=
  edible ∧ ¬(p=some «shimon-bar-yochai» ∧ forbidden)

theorem split (e f : Prop) :
    (liable none e f ∧ ¬liable (some «shimon-bar-yochai») e f) ↔ e ∧ f := by
  unfold liable
  grind

theorem distinction (e : Prop) :
    (∀ f, liable none e f ↔ liable (some «shimon-bar-yochai») e f) ↔ ¬e := by
  constructor
  · intro h
    simpa [liable] using h True
  · unfold liable
    grind

theorem noInference :
    ¬∃ f : Prop → Prop, ∀ e b, f (liable (some «shimon-bar-yochai») e b) ↔ e := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h False False
  simp [liable] at a b
  contradiction

end Talmud.InedibleDistinction
