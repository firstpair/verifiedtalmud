import VerifiedTalmud.Catalog

namespace Talmud.ForgivenNote
open Catalog

/- SOURCE: Bava Batra 147b:3.
MODELING: Nahman reports Shmuel on forgiving the transferred debt. Contrast an ordinary sale with a deathbed gift. The actor must be transferor or heir. -/

def forgivenNote (p : Person) (gift : Prop) (seller : Prop) (heir : Prop) := p=«shmuel-(amora)» ∧ (¬gift ∧ (seller ∨ heir))

theorem criterion (seller : Prop) (heir : Prop) : forgivenNote «shmuel-(amora)» False seller heir ∧ ¬forgivenNote «shmuel-(amora)» True seller heir ↔ seller ∨ heir := by
  unfold forgivenNote at *
  grind

theorem consequence (gift : Prop) (seller : Prop) (heir : Prop) : forgivenNote «shmuel-(amora)» gift seller heir ∧ ¬forgivenNote «shmuel-(amora)» gift seller False ↔ ¬gift ∧ heir ∧ ¬seller := by
  unfold forgivenNote at *
  grind

end Talmud.ForgivenNote
