import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CatalogAdditions

namespace Talmud.MixedAgeObjection
open Catalog
set_option autoImplicit false

def attempt (p : Person) (m c f : Prop) := p=«rabbi-meir» ∧ ((m → ¬f) ∧ (c → f))

def attribution15 : List String := ["והא", "קתני", "בא", "על", "יבמה", "גדולה", "תגדלנו", "אמר", "רבי", "חנינא", "חוזאה", "בא", "שאני", "והא", "תגדלנו", "קאמר", "דכל", "ביאה", "וביאה", "דאיסורא", "הוא", "אלא", "מחוורתא", "מתניתין", "דלא", "כרבי", "מאיר"]

def participant (p : Person) : Bool :=
  if p = «rav-hanina-of-hozaa» then decide ((attribution15.drop 8).take 3 = ["רבי", "חנינא", "חוזאה"]) else
  false

theorem failure (m c f : Prop) (h : attempt «rabbi-meir» m c f) (k : m) : (participant «rav-hanina-of-hozaa» = true) ∧
    (¬c ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold attempt at *
  grind

theorem singleEvent (m c f : Prop) (h : attempt «rabbi-meir» m c f) (k : c) (a : Prop) (l : a → m) : (participant «rav-hanina-of-hozaa» = true) ∧
    (¬a ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  unfold attempt at *
  grind

end Talmud.MixedAgeObjection
