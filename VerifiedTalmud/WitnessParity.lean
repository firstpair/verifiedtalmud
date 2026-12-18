import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WitnessParity
open Catalog
set_option autoImplicit false

def parallel (p : Person) (w i v : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (w ∧ (v ↔ ¬i))

def attribution5 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "אמר", "ליה", "רבה", "הכי", "קתני", "כל", "שחייב", "בבן", "חורין", "בכוונה", "על", "פי", "עדים", "כופר", "חייב", "בעבד", "קנס", "וכל", "שחייב", "בבן", "חורין", "שלא", "בכוונה", "ע\"פ", "עדים", "דמים", "חייב", "בעבד", "שלא", "בכוונה", "על", "פי", "עדים", "דמים"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution5.drop 10).take 3 = ["אמר", "ליה", "רבה"]) else
  false

theorem damages (w i v : Prop) (h : parallel «rabbi-shmuel-b-yitzhak» w i v) (x : v) : (participant «rabbah-b-nachmani» = true) ∧
    (w ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  unfold parallel at *
  grind

theorem silence (i v : Prop) : (participant «rabbah-b-nachmani» = true) ∧
    (¬parallel «rabbi-shmuel-b-yitzhak» False i v ∧ ¬parallel «rabbi-shmuel-b-yitzhak» False i (¬v)) := by
  refine ⟨by decide, ?_⟩
  unfold parallel at *
  grind

end Talmud.WitnessParity
