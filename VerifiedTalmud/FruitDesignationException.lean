import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FruitDesignationException
open Catalog

/- SOURCE: Chullin 14b:10–12.
MODELING: Compare Yehuda's permission for spontaneous liquid from fruit designated for eating with Shmuel's qualification for baskets of olives and grapes. Include no deliberate pressing. -/

def initial (p : Person) (forFood : Prop) (spontaneous : Prop) := p=«rabbi-yehudah-b-ilai» ∧ spontaneous ∧ forFood

def qualified (p : Person) (forFood : Prop) (special : Prop) (spontaneous : Prop) := p=«shmuel-(amora)» ∧ spontaneous ∧ forFood ∧ ¬special

def attribution12 : List String := ["לאו", "אתמר", "עלה", "אמר", "רב", "יהודה", "אמר", "שמואל", "מודה", "היה", "רבי", "יהודה", "לחכמים", "בסלי", "זיתים", "וענבים"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 4).take 2 = ["רב", "יהודה"]) else
  false

theorem scopeOfException (forFood : Prop) (special : Prop) (spontaneous : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (initial «rabbi-yehudah-b-ilai» forFood spontaneous ∧ ¬qualified «shmuel-(amora)» forFood special spontaneous ↔ spontaneous ∧ forFood ∧ special) := by
  refine ⟨by decide, ?_⟩
  unfold initial qualified at *
  grind

theorem whenIntentMatters (special : Prop) (spontaneous : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬(qualified «shmuel-(amora)» True special spontaneous ↔ qualified «shmuel-(amora)» False special spontaneous) ↔ spontaneous ∧ ¬special) := by
  refine ⟨by decide, ?_⟩
  unfold qualified at *
  grind

end Talmud.FruitDesignationException
