import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CreationForWhom
open Catalog

/- SOURCE: Sanhedrin 98b:13.
MODELING: Take Rav's exclusivity literally against the other two named proposals, distinguishing the three roles without identifying Messiah with either figure. -/

def onlyDavid (p : Person) (forDavid : Prop) (forMoses : Prop) (forMessiah : Prop) := p=rav ∧ forDavid ∧ ¬forMoses ∧ ¬forMessiah

def moses (p : Person) (forMoses : Prop) := p=«shmuel-(amora)» ∧ forMoses

def messiah (p : Person) (forMessiah : Prop) := p=«rabbi-yochanan-b-napacha» ∧ forMessiah

def attribution13 : List String := ["אמר", "רב", "לא", "אברי", "עלמא", "אלא", "לדוד", "ושמואל", "אמר", "למשה", "ורבי", "יוחנן", "אמר", "למשיח"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution13.drop 6).take 1 = ["לדוד"]) else
  if p = Catalog.«moses» then decide ((attribution13.drop 9).take 1 = ["למשה"]) else
  false

theorem exclusivityDoesTheWork (forDavid : Prop) (forMoses : Prop) (forMessiah : Prop) : (participant «king-david» = true ∧
     participant Catalog.«moses» = true) ∧
    (forDavid → (onlyDavid rav forDavid forMoses forMessiah ↔ ¬moses «shmuel-(amora)» forMoses ∧ ¬messiah «rabbi-yochanan-b-napacha» forMessiah)) := by
  refine ⟨by decide, ?_⟩
  unfold onlyDavid moses messiah at *
  grind

theorem multipleBeneficiaries (forDavid : Prop) (forMoses : Prop) (forMessiah : Prop) : (participant «king-david» = true ∧
     participant Catalog.«moses» = true) ∧
    (forDavid → moses «shmuel-(amora)» forMoses → messiah «rabbi-yochanan-b-napacha» forMessiah → forDavid ∧ forMoses ∧ forMessiah ∧ ¬onlyDavid rav forDavid forMoses forMessiah) := by
  refine ⟨by decide, ?_⟩
  unfold onlyDavid moses messiah at *
  grind

end Talmud.CreationForWhom
