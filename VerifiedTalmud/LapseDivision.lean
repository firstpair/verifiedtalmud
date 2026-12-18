import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LapseDivision
open Catalog
set_option autoImplicit false

def offerings (p : Person) (l : Prop) (n : Nat) := p=«abaye» ∧ ((l ∧ n=1) ∨ (¬l ∧ n=2))

def attribution8 : List String := ["אכל", "חלב", "וחלב", "בהעלם", "אחת", "[כו']:", "מתקיף", "לה", "ר'", "זירא", "אמאי", "אינו", "חייב", "אלא", "חטאת", "אחת", "והא", "ב'", "זיתי", "חלב", "אכל"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution8.drop 8).take 2 = ["ר'", "זירא"]) else
  false

theorem discriminate (l : Prop) (n : Nat) (h : offerings «abaye» l n) : (participant «rav-zera» = true) ∧
    (n>1 ↔ ¬l) := by
  refine ⟨by decide, ?_⟩
  unfold offerings at *
  grind

theorem increment (n m : Nat) (h : offerings «abaye» True n) (k : offerings «abaye» False m) : (participant «rav-zera» = true) ∧
    (m=n+1 ∧ m=2*n) := by
  refine ⟨by decide, ?_⟩
  unfold offerings at *
  grind

end Talmud.LapseDivision
