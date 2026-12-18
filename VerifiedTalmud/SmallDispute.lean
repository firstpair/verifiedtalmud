import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SmallDispute
open Catalog
set_option autoImplicit false

def repair (p : Person) (a b d x y : Nat) := p=«rabbi-hama-b-r-hanina» ∧ (d≤a ∧ x=a-d ∧ y=b+d)

def attribution3 : List String := ["(דברים", "א,", "יז)", "לא", "תגורו", "מפני", "איש", "(א\"ר", "חנן", "אל", "תכניס", "דבריך", "מפני", "איש)", "(דברים", "א,", "יז)", "כי", "המשפט", "לאלהים", "הוא", "א\"ר", "חמא", "ברבי", "חנינא", "אמר", "הקב\"ה", "לא", "דיין", "לרשעים", "שנוטלין", "מזה", "ממון", "ונותנים", "לזה", "שלא", "כדין", "אלא", "שמטריחין", "אותי", "להחזיר", "ממון", "לבעליו"]

def participant (p : Person) : Bool :=
  if p = «rebbi-hanan» then decide ((attribution3.drop 8).take 3 = ["חנן", "אל", "תכניס"]) else
  false

theorem conserve (a b d x y : Nat) (h : repair «rabbi-hama-b-r-hanina» a b d x y) : (participant «rebbi-hanan» = true) ∧
    (x+y=a+b ∧ a-x=y-b) := by
  refine ⟨by decide, ?_⟩
  unfold repair at *
  grind

theorem restore (a b d x y k : Nat) (h : repair «rabbi-hama-b-r-hanina» a b d x y) : (participant «rebbi-hanan» = true) ∧
    ((x+k=a ∧ y-k=b) ↔ k=d) := by
  refine ⟨by decide, ?_⟩
  unfold repair at *
  grind

end Talmud.SmallDispute
