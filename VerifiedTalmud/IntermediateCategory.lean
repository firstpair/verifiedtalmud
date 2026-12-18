import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IntermediateCategory
open Catalog
set_option autoImplicit false

def intermediate (p : Person) (l d : Prop) := p=«rav-zera» ∧ (¬l ∧ ¬d)

def attribution3 : List String := ["א\"ל", "ר'", "ירמיה", "לרבי", "זירא", "ומי", "אמר", "חזקיה", "הכי", "והא", "איתמר", "שחט", "בה", "שנים", "או", "רוב", "שנים", "ועדיין", "היא", "מפרכסת", "חזקיה", "אמר", "אינה", "לאברים", "ר'", "יוחנן", "אמר", "ישנה", "לאברים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 2).take 1 = ["ירמיה"]) else
  if p = «hizkiyah-b-hiyya» then decide ((attribution3.drop 6).take 2 = ["אמר", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 25).take 1 = ["יוחנן"]) else
  false

theorem dichotomy (l d : Prop) (x : intermediate «rav-zera» l d) : (participant «rabbi-yirmeyah» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬(¬l → d) ∧ ¬(¬d → l)) := by
  refine ⟨by decide, ?_⟩
  unfold intermediate at *
  grind

theorem effects (l d a b : Prop) (h : intermediate «rav-zera» l d) (x : a ↔ l) (y : b ↔ d) : (participant «rabbi-yirmeyah» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬a ∧ ¬b ∧ ¬(a ↔ ¬b)) := by
  refine ⟨by decide, ?_⟩
  unfold intermediate at *
  grind

end Talmud.IntermediateCategory
