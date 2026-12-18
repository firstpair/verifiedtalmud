import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JudgmentWindow
open Catalog
set_option autoImplicit false

def judgment (p : Person) (i j d : Nat) := p=«rav» ∧ (i≤j ∧ j<d)

def attribution6 : List String := ["והאמר", "רב", "נחמן", "תני", "חגא", "מת", "וקברו", "והילכתא", "דייתבי", "דייני", "אפומא", "דבירא"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution6.drop 0).take 3 = ["והאמר", "רב", "נחמן"]) else
  false

theorem room (i j d : Nat) (x : judgment «rav» i j d) : (participant «rav-nachman-b-yaakov» = true) ∧
    (0<d-i ∧ j-i<d-i) := by
  refine ⟨by decide, ?_⟩
  unfold judgment at *
  grind

theorem instant (i j d : Nat) (x : judgment «rav» i j d) (h : d=i+1) : (participant «rav-nachman-b-yaakov» = true) ∧
    (j=i ∧ ¬judgment «rav» i (j+1) d) := by
  refine ⟨by decide, ?_⟩
  unfold judgment at *
  grind

end Talmud.JudgmentWindow
