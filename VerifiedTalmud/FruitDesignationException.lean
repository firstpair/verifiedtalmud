import VerifiedTalmud.Catalog

namespace Talmud.FruitDesignationException
open Catalog

/- SOURCE: Chullin 14b:10–12.
MODELING: Compare Yehuda's permission for spontaneous liquid from fruit designated for eating with Shmuel's qualification for baskets of olives and grapes. Include no deliberate pressing. -/

def initial (p : Person) (forFood : Prop) (spontaneous : Prop) := p=«rabbi-yehudah-b-ilai» ∧ spontaneous ∧ forFood

def qualified (p : Person) (forFood : Prop) (special : Prop) (spontaneous : Prop) := p=«shmuel-(amora)» ∧ spontaneous ∧ forFood ∧ ¬special

theorem scopeOfException (forFood : Prop) (special : Prop) (spontaneous : Prop) : initial «rabbi-yehudah-b-ilai» forFood spontaneous ∧ ¬qualified «shmuel-(amora)» forFood special spontaneous ↔ spontaneous ∧ forFood ∧ special := by
  unfold initial qualified at *
  grind

theorem whenIntentMatters (special : Prop) (spontaneous : Prop) : ¬(qualified «shmuel-(amora)» True special spontaneous ↔ qualified «shmuel-(amora)» False special spontaneous) ↔ spontaneous ∧ ¬special := by
  unfold qualified at *
  grind

end Talmud.FruitDesignationException
