import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AmuletMeasure
open Catalog

/- SOURCE: Shabbat 79a:3.
MODELING: Nahman uses the same amulet measure for the three quantities. Treat each action separately and compare simultaneous numerical sufficiency. -/

def sized (p : Person) (carried : Nat) (tanned : Nat) (intended : Nat) (unitSize : Nat) := p=«rav-nachman-b-yaakov» ∧ unitSize≤carried ∧ unitSize≤tanned ∧ unitSize≤intended

def attribution3 : List String := ["עור", "כדי", "לעשות", "כו':", "בעא", "מיניה", "רבא", "מרב", "נחמן", "המוציא", "עור", "בכמה", "א\"ל", "כדתנן", "עור", "כדי", "לעשות", "קמיע", "[המעבדו", "בכמה", "א\"ל", "לא", "שנא]", "לעבדו", "בכמה", "א\"ל", "לא", "שנא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution3.drop 6).take 1 = ["רבא"]) else
  false

theorem smallestQuantity (carried : Nat) (tanned : Nat) (intended : Nat) (unitSize : Nat) : (participant «rava» = true) ∧
    (tanned≤carried → tanned≤intended → (sized «rav-nachman-b-yaakov» carried tanned intended unitSize ↔ unitSize≤tanned)) := by
  refine ⟨by decide, ?_⟩
  unfold sized at *
  grind

theorem tightThreshold (carried : Nat) (tanned : Nat) (intended : Nat) (unitSize : Nat) : (participant «rava» = true) ∧
    (sized «rav-nachman-b-yaakov» carried tanned intended unitSize → (¬sized «rav-nachman-b-yaakov» carried tanned intended (unitSize+1) ↔ carried=unitSize ∨ tanned=unitSize ∨ intended=unitSize)) := by
  refine ⟨by decide, ?_⟩
  unfold sized at *
  grind

end Talmud.AmuletMeasure
