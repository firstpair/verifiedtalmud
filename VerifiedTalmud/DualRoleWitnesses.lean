import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DualRoleWitnesses
open Catalog

/- SOURCE: Kiddushin 43a:18.
MODELING: Nahman allows the same pair to act as agents and witnesses. Use inclusion-exclusion to count actual people in the two roles. -/

def pair (p : Person) (agents : Nat) (witnesses : Nat) (overlap : Nat) (people : Nat) := p=«rav-nachman-b-yaakov» ∧ agents=2 ∧ witnesses=2 ∧ overlap≤2 ∧ people+overlap=agents+witnesses

def attribution18 : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "אמר", "לשנים", "צאו", "וקדשו", "לי", "את", "האשה", "הן", "הן", "שלוחיו", "הן", "הן", "עדיו", "וכן", "בגירושין"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution18.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem fullOverlap (agents : Nat) (witnesses : Nat) (overlap : Nat) (people : Nat) : (participant «rava» = true) ∧
    (pair «rav-nachman-b-yaakov» agents witnesses overlap people → (people=2 ↔ overlap=2)) := by
  refine ⟨by decide, ?_⟩
  unfold pair at *
  grind

theorem partialSharing (agents : Nat) (witnesses : Nat) (overlap : Nat) (people : Nat) : (participant «rava» = true) ∧
    (pair «rav-nachman-b-yaakov» agents witnesses overlap people → (people=3 ↔ overlap=1)) := by
  refine ⟨by decide, ?_⟩
  unfold pair at *
  grind

end Talmud.DualRoleWitnesses
