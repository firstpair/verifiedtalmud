import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LiabilityCount
open Catalog
set_option autoImplicit false

def options (p : Person) (n : Nat) := p=«rava» ∧ (n=1 ∨ n=2)

def attribution1 : List String := ["אלא", "באומר", "מותר", "דעד", "כאן", "לא", "קבעי", "מיניה", "רבא", "מרב", "נחמן", "אלא", "חדא", "מחייב", "אי", "תרתי", "מחייב", "אבל", "מיפטר", "לגמרי", "לא", "בעא", "מיניה"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution1.drop 9).take 2 = ["מרב", "נחמן"]) else
  false

theorem minimum (n : Nat) (x : options «rava» n) : (participant «rav-nachman-b-yaakov» = true) ∧
    (0<n ∧ n≤2) := by
  refine ⟨by decide, ?_⟩
  unfold options at *
  grind

theorem distance (n m : Nat) (x : options «rava» n) (y : options «rava» m) (z : n<m) : (participant «rav-nachman-b-yaakov» = true) ∧
    (n+m=3 ∧ m-n=1) := by
  refine ⟨by decide, ?_⟩
  unfold options at *
  grind

end Talmud.LiabilityCount
