import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SliceExpectation
open Catalog
set_option autoImplicit false

def blessings (p : Person) (i : Prop) (n b : Nat) := p=«rav-pappa» ∧ ((i ∧ b=1) ∨ (¬i ∧ b=n))

def attribution6 : List String := ["תא", "שמע", "דאמר", "רבי", "זירא", "אמר", "רב", "לא", "יתן", "אדם", "פרוסה", "לתוך", "פיו", "של", "שמש", "אא\"כ", "יודע", "בו", "שנטל", "ידיו", "והשמש", "מברך", "על", "כל", "כוס", "וכוס", "ואינו", "מברך", "על", "כל", "פרוסה", "ופרוסה", "ור'", "יוחנן", "אמר", "מברך", "על", "כל", "פרוסה", "ופרוסה"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 3).take 2 = ["רבי", "זירא"]) else
  if p = «rav» then decide ((attribution6.drop 5).take 3 = ["אמר", "רב", "לא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 32).take 2 = ["ור'", "יוחנן"]) else
  false

theorem single (i : Prop) (n b : Nat) (h : blessings «rav-pappa» i n b) (k : n>1) : (participant «rav-zera» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (b=1 ↔ i) := by
  refine ⟨by decide, ?_⟩
  unfold blessings at *
  grind

theorem difference (n b c : Nat) (x : blessings «rav-pappa» True n b) (y : blessings «rav-pappa» False n c) (_k : n≥1) : (participant «rav-zera» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (c-b=n-1 ∧ (b=c ↔ n=1)) := by
  refine ⟨by decide, ?_⟩
  unfold blessings at *
  grind

end Talmud.SliceExpectation
