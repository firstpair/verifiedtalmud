import VerifiedTalmud.Catalog

namespace Talmud.ServiceDistinction
open Catalog

/- SOURCE: Menachot 109a:23–24.
MODELING: For the intentional case model Nahman’s reply by the absence of the relevant service classification. Contrast Sheshet’s rejection. -/

def nahman (p : Person) (accepted : Prop) (service : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬service → accepted)

def sheshet (p : Person) (accepted : Prop) := p=«rav-sheshet» ∧ ¬accepted

theorem conflict (accepted : Prop) (service : Prop) : ¬service → (nahman «rav-nachman-b-yaakov» accepted service ↔ ¬sheshet «rav-sheshet» accepted) := by
  unfold nahman sheshet at *
  grind

theorem possibleOverlap (accepted : Prop) (service : Prop) : nahman «rav-nachman-b-yaakov» accepted service ∧ sheshet «rav-sheshet» accepted ↔ service ∧ ¬accepted := by
  unfold nahman sheshet at *
  grind

end Talmud.ServiceDistinction
