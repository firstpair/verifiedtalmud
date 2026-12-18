import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PropertyEvasion
open Catalog

/- SOURCE: Ketubot 79a:6–8.
MODELING: Zeira distinguishes transfers of everything from partial transfers with no protective clause. Work with a positive gift within the estate. -/

def propertyEvasion (p : Person) (gift : Nat) (estate : Nat) (clause : Prop) := p=«rav-zera» ∧ (gift=estate ∨ clause)

def attribution8 : List String := ["ואי", "לא", "קננהי", "לוקח", "ניקנינהו", "בעל", "אמר", "אביי", "עשאום", "כנכסים", "שאין", "ידועין", "לבעל", "ואליבא", "דר\"ש:"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution8.drop 6).take 2 = ["אמר", "אביי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution8.drop 14).take 1 = ["דר\"ש:"]) else
  false

theorem criterion (gift : Nat) (estate : Nat) (h : gift≤estate) : (participant «abaye» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (propertyEvasion «rav-zera» gift estate True ∧ ¬propertyEvasion «rav-zera» gift estate False ↔ gift<estate) := by
  refine ⟨by decide, ?_⟩
  unfold propertyEvasion at *
  grind

theorem consequence (gift : Nat) (estate : Nat) (clause : Prop) (h : propertyEvasion «rav-zera» gift estate clause) : (participant «abaye» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (¬propertyEvasion «rav-zera» gift (estate+1) clause ↔ ¬clause) := by
  refine ⟨by decide, ?_⟩
  unfold propertyEvasion at *
  grind

end Talmud.PropertyEvasion
