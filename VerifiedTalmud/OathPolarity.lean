import VerifiedTalmud.Catalog

namespace Talmud.OathPolarity
open Catalog

/- SOURCE: Shevuot 49b:11.
MODELING: Apply Rav’s positive and negative form criterion and Samuel’s future criterion to the disputed oath. Other conditions held fixed. -/

def first (p : Person) (bothForms : Prop) (liable : Prop) := p=rav ∧ (liable ↔ bothForms)

def second (p : Person) (future : Prop) (liable : Prop) := p=«shmuel-(amora)» ∧ (liable ↔ future)

theorem rivalAccounts (bothForms : Prop) (future : Prop) (liable : Prop) : ¬(first rav bothForms liable ↔ second «shmuel-(amora)» future liable) ↔ ¬(bothForms ↔ future) := by
  unfold first second at *
  grind

theorem pastAct (bothForms : Prop) (future : Prop) (liable : Prop) : bothForms → ¬future → (first rav bothForms liable ∧ ¬second «shmuel-(amora)» future liable ↔ liable) := by
  unfold first second at *
  grind

end Talmud.OathPolarity
