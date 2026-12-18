import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MarriageWaitingDecree
open Catalog
set_option autoImplicit false

def allowed (p : Person) (n : Nat) := p=«rabbi-yose-b-chalafta» ∨ (p=«rabbi-meir» ∧ 3≤n)

def attribution20 : List String := ["ומאי", "קושיא", "דלמא", "לאפוקי", "מדרב", "נחמן", "אמר", "שמואל", "דאמר", "הלכה", "כרבי", "מאיר", "בגזירותיו"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution20.drop 3).take 3 = ["לאפוקי", "מדרב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((attribution20.drop 4).take 4 = ["מדרב", "נחמן", "אמר", "שמואל"]) else
  false

theorem difference (n : Nat) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((allowed «rabbi-yose-b-chalafta» n ∧ ¬allowed «rabbi-meir» n ↔ n<3)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold allowed at *
  grind

theorem delay (n k : Nat) (h : n<3) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((allowed «rabbi-meir» (n+k) ↔ 3-n≤k) ∧ allowed «rabbi-yose-b-chalafta» n) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold allowed at *
  grind

end Talmud.MarriageWaitingDecree
