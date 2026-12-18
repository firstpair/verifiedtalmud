import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DividedIntention
open Catalog
set_option autoImplicit false

def split (p : Person) (s m : Prop) := p=«abaye» ∧ (s → m) ∨ p=«rava» ∧ ¬m

def attribution6 : List String := ["אמר", "אביי", "בהא", "ודאי", "מודה", "רבי", "מאיר", "רבא", "אמר", "עדיין", "היא", "מחלוקת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution6.drop 5).take 2 = ["רבי", "מאיר"]) else
  false

theorem contrast (s m : Prop) : (participant «rabbi-meir» = true) ∧
    (split «abaye» s m ∧ split «rava» s m ↔ ¬s ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «rava» := by decide
  unfold split at *
  grind

theorem reply (s : Prop) : (participant «rabbi-meir» = true) ∧
    (split «abaye» s False ∧ split «rava» s False ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «rava» := by decide
  unfold split at *
  grind

end Talmud.DividedIntention
