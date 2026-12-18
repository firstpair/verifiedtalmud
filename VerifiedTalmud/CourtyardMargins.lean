import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CourtyardMargins
open Catalog
set_option autoImplicit false

/- Integral handbreadths. Ten and eleven cubits give a six-unit margin. -/
def exampleCase (p : Person) (a b : Nat) :=
  p = «rav-adda-b-avimi» ∧ 10*6+a+b = 11*6

def reconciliation (p : Person) (a b : Nat) :=
  p = «rav-zera» ∧ ((0 < a ∧ 0 < b) ∨ 4 ≤ a ∨ 4 ≤ b)

def attribution10 : List String := ["אמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "חצר", "צריכה", "שני", "פסין", "אמר", "ליה", "רבי", "זירא", "לרבי", "אסי", "מי", "אמר", "רבי", "יוחנן", "הכי", "והא", "את", "הוא", "דאמרת", "משמיה", "דר'", "יוחנן", "פסי", "חצר", "צריכין", "שיהא", "בהן", "ד'", "וכי", "תימא", "ארבעה", "מכאן", "וארבעה", "מכאן"]
def attribution11 : List String := ["והתני", "רב", "אדא", "בר", "אבימי", "קמיה", "דרבי", "חנינא", "ואמרי", "לה", "קמיה", "דר'", "חנינא", "בר", "פפי", "קטנה", "בעשר", "וגדולה", "באחת", "עשרה"]
def attribution13 : List String := ["והדתני", "אדא", "בר", "אבימי", "רבי", "היא", "וסבר", "לה", "כרבי", "יוסי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution10.drop 0).take 3 = ["אמר", "רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 4).take 3 = ["רבי", "יוחנן", "חצר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution11.drop 6).take 2 = ["דרבי", "חנינא"]) else
  if p = «rabbi-hanina-b-pappa1» then decide ((attribution11.drop 12).take 3 = ["חנינא", "בר", "פפי"]) else
  if p = «rabi» then decide ((attribution13.drop 4).take 2 = ["רבי", "היא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution13.drop 8).take 2 = ["כרבי", "יוסי"]) else
  false

theorem budget (a b : Nat) (h : exampleCase «rav-adda-b-avimi» a b) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-hanina-b-pappa1» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (¬(4 ≤ a ∧ 4 ≤ b) ∧ ((3 ≤ a ∧ 3 ≤ b) ↔ a = 3 ∧ b = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold exampleCase at h
  omega

theorem all_splits (a b : Nat) (h : exampleCase «rav-adda-b-avimi» a b) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-hanina-b-pappa1» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (reconciliation «rav-zera» a b) := by
  refine ⟨by decide, ?_⟩
  unfold exampleCase at h
  exact ⟨rfl,by omega⟩

theorem sufficient_total (n : Nat) :
    (∀ a b, a+b = n → reconciliation «rav-zera» a b) ↔ 4 ≤ n := by
  constructor
  · intro h
    have e := (h n 0 (by omega)).2
    omega
  · intro h a b e
    exact ⟨rfl,by omega⟩

theorem balanced_exception :
    reconciliation «rav-zera» 1 1 ∧ ¬reconciliation «rav-zera» 2 0 := by
  simp [reconciliation]

end Talmud.CourtyardMargins
