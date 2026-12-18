import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SoleDirection
open Catalog
set_option autoImplicit false

def leadership (p : Person) (e c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<e ∧ c=1)

def attribution7 : List String := ["כתיב", "(דברים", "לא,", "ז)", "כי", "אתה", "תבוא", "וכתיב", "(דברים", "לא,", "כג)", "כי", "אתה", "תביא", "אמר", "רבי", "יוחנן", "אמר", "לו", "משה", "ליהושע", "אתה", "והזקנים", "שבדור", "עמהם", "אמר", "לו", "הקב\"ה", "טול", "מקל", "והך", "על", "קדקדם", "דבר", "אחד", "לדור", "ואין", "שני", "דברין", "לדור"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution7.drop 19).take 1 = ["משה"]) else
  if p = «joshua» then decide ((attribution7.drop 20).take 1 = ["ליהושע"]) else
  false

theorem distinction (e c : Nat) (x : leadership «rabbi-yochanan-b-napacha» e c) : (participant «moses» = true ∧
     participant «joshua» = true) ∧
    (c<e+1 ∧ e+1-c=e) := by
  refine ⟨by decide, ?_⟩
  unfold leadership at *
  grind

theorem cap (e c j : Nat) (x : leadership «rabbi-yochanan-b-napacha» e c) (h : j+1≤c) : (participant «moses» = true ∧
     participant «joshua» = true) ∧
    (j=0 ∧ j<e) := by
  refine ⟨by decide, ?_⟩
  unfold leadership at *
  grind

end Talmud.SoleDirection
