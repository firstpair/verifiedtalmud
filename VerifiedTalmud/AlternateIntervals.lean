import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AlternateIntervals
open Catalog
set_option autoImplicit false

def variants (p : Person) (a b : Nat) := p=«rav-yosef-b-chiyya» ∧ (b=a+33 ∨ b=a+34)

def attribution4 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "עוירא", "א\"ר", "יצחק", "מעשה", "ונשתהה", "הולד", "אחר", "חבירו", "ל\"ג", "יום", "א\"ל", "רב", "יוסף", "ל\"ד", "אמרת", "לן"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avira» then decide ((attribution4.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "עוירא"]) else
  if p = «rabbi-yitzhak» then decide ((attribution4.drop 7).take 2 = ["יצחק", "מעשה"]) else
  false

theorem disagreement (a b : Nat) (x : variants «rav-yosef-b-chiyya» a b) : (participant «rav-aha-b-rav-avira» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (b≠a+23 ∧ 10≤b-(a+23) ∧ b-(a+23)≤11) := by
  refine ⟨by decide, ?_⟩
  unfold variants at *
  grind

theorem align (a b t : Nat) (x : variants «rav-yosef-b-chiyya» a b) (h : b=t+23) : (participant «rav-aha-b-rav-avira» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (t=a+10 ∨ t=a+11) := by
  refine ⟨by decide, ?_⟩
  unfold variants at *
  grind

end Talmud.AlternateIntervals
