import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EruvAgency
open Catalog

/- SOURCE: Eruvin 81b:11–13.
MODELING: Model Shmuel's three distinctions jointly for householder or baker, coin or utensil and the two specified forms of request. No independent defect is present. -/

def acquired (p : Person) (baker : Prop) (money : Prop) (appoint : Prop) := p=«shmuel-(amora)» ∧ (¬baker ∨ ¬money ∨ appoint)

def attribution11 : List String := ["ומודים", "בשאר", "כל", "האדם", "כו':", "מאן", "שאר", "כל", "אדם", "אמר", "רב", "בעל", "הבית"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution11.drop 10).take 3 = ["רב", "בעל", "הבית"]) else
  false

theorem necessaryCombinationForFailure (baker : Prop) (money : Prop) (appoint : Prop) : (participant «rav» = true) ∧
    (¬acquired «shmuel-(amora)» baker money appoint ↔ baker ∧ money ∧ ¬appoint) := by
  refine ⟨by decide, ?_⟩
  unfold acquired at *
  grind

theorem effectOfWording (baker : Prop) (money : Prop) : (participant «rav» = true) ∧
    (¬(acquired «shmuel-(amora)» baker money False ↔ acquired «shmuel-(amora)» baker money True) ↔ baker ∧ money) := by
  refine ⟨by decide, ?_⟩
  unfold acquired at *
  grind

end Talmud.EruvAgency
