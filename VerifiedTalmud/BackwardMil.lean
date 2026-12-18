import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BackwardMil
open Catalog

/- SOURCE: Chullin 123a:1–2.
MODELING: Use arbitrary ticks per mil for Aha bar Yaakov’s inference on returning. Take the forward four-mil allowance inclusively and the return limit strictly. No practical ruling. -/

def required (p : Person) (ahead : Prop) (distance unit : Nat) :=
 p=«rav-aha-b-yaakov» ∧ ((ahead ∧ distance≤4*unit) ∨ (¬ahead ∧ distance<unit))

def attribution2 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "לא", "שנו", "אלא", "לפניו", "אבל", "לאחריו", "אפילו", "מיל", "אחד", "אינו", "חוזר", "רב", "אחא", "בר", "יעקב", "אמר", "ומינה", "מיל", "הוא", "דאינו", "חוזר", "הא", "פחות", "ממיל", "חוזר:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution2.drop 0).take 4 = ["א\"ר", "יוסי", "בר'", "חנינא"]) else
  false

theorem gap (d u : Nat) : (participant «rabbi-yose-b-chanina» = true) ∧
    (required «rav-aha-b-yaakov» True d u ∧ ¬required «rav-aha-b-yaakov» False d u ↔ u≤d ∧ d≤4*u) := by
  refine ⟨by decide, ?_⟩
  unfold required at *
  grind

theorem edge (d u : Nat) : (participant «rabbi-yose-b-chanina» = true) ∧
    (required «rav-aha-b-yaakov» False d u ∧ ¬required «rav-aha-b-yaakov» False (d+1) u ↔ d+1=u) := by
  refine ⟨by decide, ?_⟩
  unfold required at *
  grind

end Talmud.BackwardMil
