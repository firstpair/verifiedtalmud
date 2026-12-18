import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JobSignals
open Catalog
set_option autoImplicit false

def signals (p : Person) (c t : Prop) := p=«job-of-uz» ∧ (c ∨ t)

def attribution5 : List String := ["מנא", "הוו", "ידעי", "איכא", "דאמרי", "כלילא", "הוה", "להו", "ואיכא", "דאמרי", "אילני", "הוה", "להו", "וכיון", "דכמשי", "הוו", "ידעי", "אמר", "רבא", "היינו", "דאמרי", "אינשי", "או", "חברא", "כחברי", "דאיוב", "או", "מיתותא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution5.drop 18).take 1 = ["רבא"]) else
  false

theorem distinguish (c t : Prop) (x : signals «job-of-uz» c t) : (participant «rava» = true) ∧
    ((¬signals «job-of-uz» False t ↔ c ∧ ¬t) ∧ (¬signals «job-of-uz» c False ↔ t ∧ ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold signals at *
  grind

theorem same (c t : Prop) (f : Prop → Prop) (y : f (signals «job-of-uz» True False) ↔ c) : (participant «rava» = true) ∧
    ((f (signals «job-of-uz» False True) ↔ t) ↔ (c ↔ t)) := by
  refine ⟨by decide, ?_⟩
  unfold signals at *
  grind

end Talmud.JobSignals
