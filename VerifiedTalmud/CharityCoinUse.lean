import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CharityCoinUse
open Catalog
set_option autoImplicit false

def coin (p : Person) (l r : Prop) := p=«rav-zera» ∧ l ∧ r ∨ p=«rava» ∧ r

def attribution10 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבהו", "האומר", "סלע", "זו", "לצדקה", "מותר", "לשנותה", "סבור", "מינה", "לעצמו", "אין", "לאחר", "לא", "איתמר", "אמר", "רב", "אמי", "אמר", "רבי", "יוחנן", "בין", "לעצמו", "בין", "לאחר"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution10.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabba-bar-abbahu-eruvin» then decide ((attribution10.drop 4).take 3 = ["רבה", "בר", "אבהו"]) else
  if p = «rabbi-ammi» then decide ((attribution10.drop 21).take 2 = ["רב", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 24).take 2 = ["רבי", "יוחנן"]) else
  false

theorem separate (l r : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabba-bar-abbahu-eruvin» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((coin «rava» l r ∧ ¬coin «rav-zera» l r) ↔ ¬l ∧ r) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-zera» ≠ «rava» := by decide
  unfold coin at *
  grind

theorem infer (l r : Prop) (h : coin «rava» l r) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabba-bar-abbahu-eruvin» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((coin «rav-zera» l r ↔ ¬coin «rav-zera» (¬l) r)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-zera» ≠ «rava» := by decide
  unfold coin at *
  grind

end Talmud.CharityCoinUse
