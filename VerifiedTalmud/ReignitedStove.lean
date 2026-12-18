import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReignitedStove
open Catalog
set_option autoImplicit false

def leaveOn (p : Person) (a w d u q : Prop) := p=«rabbi-oshaya» ∧ ((a ∧ w → u) ∧ (a ∧ d → q))

def attribution11 : List String := ["אמר", "ר'", "יצחק", "בר", "נחמני", "א\"ר", "אושעיא", "קטמה", "והובערה", "משהין", "עליה", "חמין", "שהוחמו", "כל", "צורכן", "ותבשיל", "שבישל", "כל", "צורכו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahmani» then decide ((attribution11.drop 1).take 4 = ["ר'", "יצחק", "בר", "נחמני"]) else
  false

theorem joint (a w d : Prop) (h : w ∧ d) : (participant «rabbi-yitzhak-b-nahmani» = true) ∧
    ((leaveOn «rabbi-oshaya» a w d False False ↔ ¬a) ∧ (a → ¬leaveOn «rabbi-oshaya» a w d True False ∧ ¬leaveOn «rabbi-oshaya» a w d False True)) := by
  refine ⟨by decide, ?_⟩
  unfold leaveOn at *
  grind

theorem limit (a w d : Prop) (h : a) : (participant «rabbi-yitzhak-b-nahmani» = true) ∧
    ((leaveOn «rabbi-oshaya» a w d True False ↔ ¬d) ∧ (leaveOn «rabbi-oshaya» a w d False True ↔ ¬w)) := by
  refine ⟨by decide, ?_⟩
  unfold leaveOn at *
  grind

end Talmud.ReignitedStove
