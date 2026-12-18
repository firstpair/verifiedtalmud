import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DeliveryPair
open Catalog
set_option autoImplicit false

def pair (p : Person) (x y : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (x=2 ∧ y=3 ∨ x=3 ∧ y=2)

def attribution7 : List String := ["איתמר", "בפני", "כמה", "נותנו", "לה", "רבי", "יוחנן", "ור'", "חנינא", "חד", "אמר", "בפני", "שנים", "וחד", "אמר", "בפני", "שלשה"]
def attribution8 : List String := ["תסתיים", "דר'", "יוחנן", "הוא", "דאמר", "בפני", "שנים", "דרבין", "בר", "רב", "חסדא", "אייתי", "גיטא", "לקמיה", "דר'", "יוחנן", "ואמר", "ליה", "זיל", "הב", "לה", "באפי", "תרי", "ואימא", "להו", "בפ\"נ", "ובפני", "נחתם", "תסתיים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 7).take 2 = ["ור'", "חנינא"]) else
  if p = «ravin-b-rav-hisda» then decide ((attribution8.drop 7).take 4 = ["דרבין", "בר", "רב", "חסדא"]) else
  false

theorem resolve (x y : Nat) (x₁ : pair «rabbi-yochanan-b-napacha» x y) (y₁ : x≤2) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «ravin-b-rav-hisda» = true) ∧
    (y=3 ∧ y=x+1) := by
  refine ⟨by decide, ?_⟩
  unfold pair at *
  grind

theorem ambiguity (x y : Nat) (h : pair «rabbi-yochanan-b-napacha» x y) (n : Nat) (x₁ : 3≤n) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «ravin-b-rav-hisda» = true) ∧
    (pair «rabbi-yochanan-b-napacha» y x ∧ x≤n ∧ y≤n ∧ x≠y) := by
  refine ⟨by decide, ?_⟩
  unfold pair at *
  grind

end Talmud.DeliveryPair
