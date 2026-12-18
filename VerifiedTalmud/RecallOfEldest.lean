import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RecallOfEldest
open Catalog
set_option autoImplicit false

def explains (r w : Prop) := (r ∨ ¬w)

def attribution2 : List String := ["והכי", "איתמר", "חליצת", "קטן", "וחליצת", "גדול", "פליגי", "בה", "ר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר", "חליצת", "גדול", "עדיפא", "וחד", "אמר", "כי", "הדדי", "נינהו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 8).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution2.drop 10).take 4 = ["ור'", "יהושע", "בן", "לוי"]) else
  false

theorem available (r w : Prop) (h : explains r w) (k : w) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (r ∧ explains r False) := by
  refine ⟨by decide, ?_⟩
  unfold explains at *
  grind

theorem ambiguous : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (explains True False ∧ explains False False) := by
  refine ⟨by decide, ?_⟩
  unfold explains at *
  grind

end Talmud.RecallOfEldest
