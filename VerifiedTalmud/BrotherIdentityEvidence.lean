import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BrotherIdentityEvidence
open Catalog
set_option autoImplicit false

def proofRule (w r a f : Prop) := ((a ↔ w) ∧ (f ↔ w ∨ r))

def attribution13 : List String := ["אשתמודעינהו", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "בעדים", "וחד", "אמר", "אפילו", "קרוב", "אפילו", "אשה", "והלכתא", "גלויי", "מילתא", "בעלמא", "הוא", "ואפילו", "קרוב", "ואפילו", "אשה:"]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution13.drop 3).take 2 = ["רב", "אחא"]) else
  if p = «ravina-unspecified» then decide ((attribution13.drop 5).take 1 = ["ורבינא"]) else
  false

theorem comparison (w r a f : Prop) (h : proofRule w r a f) : (participant «rav-aha» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((a → f) ∧ ((f ∧ ¬a) ↔ r ∧ ¬w)) := by
  refine ⟨by decide, ?_⟩
  unfold proofRule at *
  grind

theorem consensus (w r a f : Prop) (h : proofRule w r a f) : (participant «rav-aha» = true ∧
     participant «ravina-unspecified» = true) ∧
    (((a ↔ f) ↔ (r → w))) := by
  refine ⟨by decide, ?_⟩
  unfold proofRule at *
  grind

end Talmud.BrotherIdentityEvidence
