import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AfflictionCount
open Catalog
set_option autoImplicit false

def categories (p : Person) (m n : Nat) := p=«rav-chisda» ∧ (m≤1 ∧ n+m=6)

def attribution12 : List String := ["הני", "חמשה", "הוו", "ואנן", "שיתא", "תנן", "שתיה", "בכלל", "אכילה", "היא", "דאמר", "ריש", "לקיש", "מנין", "לשתיה", "שהיא", "בכלל", "אכילה", "שנאמר", "(דברים", "יד,", "כג)", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "תירושך", "ויצהרך", "תירוש", "חמרא", "הוא", "וקרי", "ליה", "ואכלת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution12.drop 11).take 2 = ["ריש", "לקיש"]) else
  false

theorem required (m n : Nat) (x : categories «rav-chisda» m n) : (participant «rabbi-shimon-b-lakish» = true) ∧
    ((n=5 ↔ m=1) ∧ (n=6 ↔ m=0)) := by
  refine ⟨by decide, ?_⟩
  unfold categories at *
  grind

theorem uniqueness (m n k : Nat) (x : categories «rav-chisda» m n) (y : categories «rav-chisda» k n) : (participant «rabbi-shimon-b-lakish» = true) ∧
    (m=k ∧ n≥5) := by
  refine ⟨by decide, ?_⟩
  unfold categories at *
  grind

end Talmud.AfflictionCount
