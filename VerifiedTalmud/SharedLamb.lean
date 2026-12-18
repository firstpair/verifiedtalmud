import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SharedLamb
open Catalog

/- SOURCE: Pesachim 88a:15–16.
MODELING: Naḥman reconciles the reports about a jointly owned slave through partner objections. Model mutual freedom as neither owner objecting to the choice, without assigning simultaneous membership. -/

def sharedLamb (p : Person) (first : Prop) (second : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬first ∧ ¬second)

def attribution15 : List String := ["עבד", "של", "שני", "שותפין", "וכו':", "רמי", "ליה", "רב", "עינא", "סבא", "לר\"נ", "תנן", "עבד", "של", "שני", "שותפין", "לא", "יאכל", "משל", "שניהן", "והתניא", "רצה", "מזה", "אוכל", "רצה", "מזה", "אוכל"]

def participant (p : Person) : Bool :=
  if p = «rav-eina-the-elder» then decide ((attribution15.drop 7).take 3 = ["רב", "עינא", "סבא"]) else
  false

theorem criterion (first : Prop) (second : Prop) : (participant «rav-eina-the-elder» = true) ∧
    (¬sharedLamb «rav-nachman-b-yaakov» first second ∧ sharedLamb «rav-nachman-b-yaakov» False second ↔ first ∧ ¬second) := by
  refine ⟨by decide, ?_⟩
  unfold sharedLamb at *
  grind

theorem consequence (first : Prop) (second : Prop) : (participant «rav-eina-the-elder» = true) ∧
    (sharedLamb «rav-nachman-b-yaakov» first second ↔ sharedLamb «rav-nachman-b-yaakov» second first) := by
  refine ⟨by decide, ?_⟩
  unfold sharedLamb at *
  grind

end Talmud.SharedLamb
