import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CustomaryInsulation
open Catalog

/- SOURCE: Shabbat 51a:3–4.
MODELING: Compare Shmuel's permission with the limited inference Abaye says one might draw from the water vessel. Evaluate positive coverage only. -/

def general (p : Person) (cold : Prop) := p=«shmuel-(amora)» ∧ cold

def limited (p : Person) (cold : Prop) (usual : Prop) := p=abaye ∧ cold ∧ ¬usual

def attribution3 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "מותר", "להטמין", "את", "הצונן", "אמר.", "רב", "יוסף", "מאי", "קמ\"ל", "תנינא", "ממלא", "אדם", "קיתון", "ונותן", "תחת", "הכר", "או", "תחת", "הכסת"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution3.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem newCase (cold : Prop) (usual : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (general «shmuel-(amora)» cold ∧ ¬limited abaye cold usual ↔ cold ∧ usual) := by
  refine ⟨by decide, ?_⟩
  unfold general limited at *
  grind

theorem testingASourceExample (cold : Prop) (usual : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬usual → (general «shmuel-(amora)» cold ↔ limited abaye cold usual)) := by
  refine ⟨by decide, ?_⟩
  unfold general limited at *
  grind

end Talmud.CustomaryInsulation
