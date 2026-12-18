import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HandfulCombinations
open Catalog
set_option autoImplicit false

def reading (p : Person) (v r a : Prop) := p=«yehudah-b-hiyya» ∧ ((a ↔ v ∨ r))

def attribution15 : List String := ["ורבי", "ינאי", "אמר", "כיון", "שקמצו", "מכלי", "שרת", "מעלהו", "ומקטירו", "אפילו", "בהמיינו", "ואפילו", "במקידה", "של", "חרש", "רב", "נחמן", "בר", "יצחק", "אמר", "הכל", "מודים", "בקומץ", "שטעון", "קידוש"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((attribution15.drop 0).take 2 = ["ורבי", "ינאי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution15.drop 15).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem omission (v r a : Prop) (h : reading «yehudah-b-hiyya» v r a) : (participant «rabbi-yannai» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    ((¬a ↔ ¬v ∧ ¬r)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem independence : (participant «rabbi-yannai» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (reading «yehudah-b-hiyya» True False True ∧ reading «yehudah-b-hiyya» False True True ∧ ¬reading «yehudah-b-hiyya» False False True) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.HandfulCombinations
