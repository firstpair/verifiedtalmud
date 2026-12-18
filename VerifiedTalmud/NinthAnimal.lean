import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NinthAnimal
open Catalog
set_option autoImplicit false

def extra (p : Person) (i : Nat) (mistake : Prop) := (i=9 ∨ i=11) ∧ ((p=«rav-nachman-b-yaakov» ∧ mistake) ∨ p=«rav-chisda»)

def attribution9 : List String := ["אמר", "מר", "אי", "אתם", "מודים", "שאילו", "קרא", "לתשיעי", "עשירי", "כו':", "איתמר", "מעשר", "רב", "נחמן", "אמר", "טעותו", "ולא", "כוונתו", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "אמרי", "טעותו", "וכ\"ש", "כוונתו"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution9.drop 18).take 3 = ["רב", "חסדא", "ורבה"]) else
  if p = «rabbah-b-rav-huna» then decide ((attribution9.drop 20).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  false

theorem test (i : Nat) (m : Prop) : (participant «rabbah-b-rav-huna» = true) ∧
    (extra «rav-chisda» i m ∧ ¬extra «rav-nachman-b-yaakov» i m ↔ (i=9 ∨ i=11) ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  unfold extra at *
  grind

theorem mirror (i j : Nat) (m : Prop) (a : i+j=20) : (participant «rav-chisda» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    (extra «rav-nachman-b-yaakov» i m ↔ extra «rav-nachman-b-yaakov» j m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  unfold extra at *
  grind

end Talmud.NinthAnimal
