import VerifiedTalmud.Catalog

namespace Talmud.MistakenPatriarchs
open Catalog

/- SOURCE: Bava Metzia 87a:14.
MODELING: Formalize the narrative's reciprocal mistakes between Abraham and Isaac before recognizable age. Correct identification afterward assumes the distinguishing mark is used. -/

def father (p : Person) (seekFather : Prop) (addressFather : Prop) (visible : Prop) := p=«abraham» ∧ seekFather ∧ (addressFather ↔ visible)

def son (p : Person) (seekFather : Prop) (addressFather : Prop) (visible : Prop) := p=«isaac» ∧ ¬seekFather ∧ (addressFather ↔ ¬visible)

theorem commonExplanation (seekFather : Prop) (addressFather : Prop) (visible : Prop) : (father «abraham» seekFather addressFather visible ∨ son «isaac» seekFather addressFather visible) ↔ ((seekFather ↔ addressFather) ↔ visible) := by
  unfold father son at *
  grind

theorem noUnchangedResponse (seekFather : Prop) (addressFather : Prop) : (father «abraham» seekFather addressFather True ∨ son «isaac» seekFather addressFather True) → ¬(father «abraham» seekFather addressFather False ∨ son «isaac» seekFather addressFather False) := by
  unfold father son at *
  grind

end Talmud.MistakenPatriarchs
