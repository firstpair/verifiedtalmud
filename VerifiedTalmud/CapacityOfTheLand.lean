import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CapacityOfTheLand
open Catalog
set_option autoImplicit false

def reports (p : Person) (c o : Nat) := p=«ulla» ∧ (c<600000 ∧ 600000≤o)

def attribution13 : List String := ["אמר", "עולא", "לדידי", "חזי", "לי", "ההוא", "אתרא", "ואפילו", "שיתין", "ריבוותא", "קני", "לא", "מחזיק", "אמר", "ליה", "ההוא", "צדוקי", "לרבי", "חנינא", "שקורי", "משקריתו", "אמר", "ליה", "(ירמיהו", "ג,", "יט)", "ארץ", "צבי", "כתיב", "בה", "מה", "צבי", "זה", "אין", "עורו", "מחזיק", "את", "בשרו", "אף", "ארץ", "ישראל", "בזמן", "שיושבין", "עליה", "רווחא", "ובזמן", "שאין", "יושבין", "עליה", "גמדא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hanina-land-of-the-deer» then decide ((attribution13.drop 17).take 2 = ["לרבי", "חנינא"]) else
  if p = «jeremiah» then decide ((attribution13.drop 23).take 1 = ["(ירמיהו"]) else
  false

theorem gap (c o : Nat) (h : reports «ulla» c o) : (participant «rabbi-hanina-land-of-the-deer» = true ∧
     participant «jeremiah» = true) ∧
    (c<o ∧ 600000-c≤o-c) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

theorem constant (c : Nat) : (participant «rabbi-hanina-land-of-the-deer» = true ∧
     participant «jeremiah» = true) ∧
    (¬reports «ulla» c c ∧ ¬reports «ulla» (c+1) c) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

end Talmud.CapacityOfTheLand
