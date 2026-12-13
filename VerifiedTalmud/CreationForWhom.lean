import VerifiedTalmud.Catalog

namespace Talmud.CreationForWhom
open Catalog

/- SOURCE: Sanhedrin 98b:13.
MODELING: Take Rav's exclusivity literally against the other two named proposals, distinguishing the three roles without identifying Messiah with either figure. -/

def onlyDavid (p : Person) (forDavid : Prop) (forMoses : Prop) (forMessiah : Prop) := p=rav ∧ forDavid ∧ ¬forMoses ∧ ¬forMessiah

def moses (p : Person) (forMoses : Prop) := p=«shmuel-(amora)» ∧ forMoses

def messiah (p : Person) (forMessiah : Prop) := p=«rabbi-yochanan-b-napacha» ∧ forMessiah

theorem exclusivityDoesTheWork (forDavid : Prop) (forMoses : Prop) (forMessiah : Prop) : forDavid → (onlyDavid rav forDavid forMoses forMessiah ↔ ¬moses «shmuel-(amora)» forMoses ∧ ¬messiah «rabbi-yochanan-b-napacha» forMessiah) := by
  unfold onlyDavid moses messiah at *
  grind

theorem multipleBeneficiaries (forDavid : Prop) (forMoses : Prop) (forMessiah : Prop) : forDavid → moses «shmuel-(amora)» forMoses → messiah «rabbi-yochanan-b-napacha» forMessiah → forDavid ∧ forMoses ∧ forMessiah ∧ ¬onlyDavid rav forDavid forMoses forMessiah := by
  unfold onlyDavid moses messiah at *
  grind

end Talmud.CreationForWhom
