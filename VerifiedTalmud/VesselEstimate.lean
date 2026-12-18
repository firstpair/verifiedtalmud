import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VesselEstimate
open Catalog

/- SOURCE: Chullin 97b:7.
MODELING: Combine broth, solids and pieces in the base. Compare the two versions of Hanina's pot term at an arbitrary fixed threshold. -/

def whole (food : Nat) (pot : Nat) (target : Nat) := target≤food+pot

def content (food : Nat) (absorbed : Nat) (target : Nat) := target≤food+absorbed

def attribution7 : List String := ["אמר", "רבי", "חנינא", "כשהן", "משערין", "משערין", "ברוטב", "ובקיפה", "ובחתיכות", "ובקדרה", "איכא", "דאמרי", "בקדרה", "עצמה", "ואיכא", "דאמרי", "במאי", "דבלעה", "קדרה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 1).take 2 = ["רבי", "חנינא"]) else
  false

theorem extraRange (food : Nat) (pot : Nat) (absorbed : Nat) (target : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    (whole food pot target ∧ ¬content food absorbed target ↔ food+absorbed<target ∧ target≤food+pot) := by
  refine ⟨by decide, ?_⟩
  unfold whole content at *
  grind

theorem noReversal (food : Nat) (pot : Nat) (absorbed : Nat) (target : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    (absorbed≤pot → content food absorbed target → whole food pot target) := by
  refine ⟨by decide, ?_⟩
  unfold whole content at *
  grind

end Talmud.VesselEstimate
