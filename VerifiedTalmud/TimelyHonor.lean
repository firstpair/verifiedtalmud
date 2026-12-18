import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TimelyHonor
open Catalog
set_option autoImplicit false

def explanation (p : Person) (h f t r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h ∧ ¬f ∧ (h ↔ t ∨ r))

def attribution5 : List String := ["אמר", "רבי", "יוסי", "בר", "אבין", "בוא", "וראה", "כמה", "חביבה", "מצוה", "בשעתה", "שהרי", "מפניהם", "עומדים", "מפני", "תלמידי", "חכמים", "אין", "עומדים", "ודלמא", "שאני", "התם", "דא\"כ", "אתה", "מכשילן", "לעתיד", "לבא"]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 1).take 4 = ["רבי", "יוסי", "בר", "אבין"]) else
  false

theorem residual (h f t r : Prop) (x : explanation «rabbi-yochanan-b-napacha» h f t r) (n : ¬t) : (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (r ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

theorem underdetermined : (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (explanation «rabbi-yochanan-b-napacha» True False False True ∧ explanation «rabbi-yochanan-b-napacha» True False True False) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

end Talmud.TimelyHonor
