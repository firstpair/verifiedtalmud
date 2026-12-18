import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SubstituteDilemma
open Catalog
set_option autoImplicit false

def liability (p : Person) (r a s : Prop) := p=«abaye» ∧ (s ∧ (r → a))

def attribution6 : List String := ["גמ׳", "אמר", "רבא", "בר", "רב", "עזא", "בען", "במערבא", "המטיל", "מום", "בתמורת", "בכור", "ומעשר", "מהו", "מי", "אמרינן", "כיון", "דלא", "קריבן", "לא", "מיחייב", "או", "דילמא", "כיון", "דקדשו", "מיחייב"]

def participant (p : Person) : Bool :=
  if p = «rava-bar-rav-azza» then decide ((attribution6.drop 2).take 4 = ["רבא", "בר", "רב", "עזא"]) else
  false

theorem divide (a s : Prop) : (participant «rava-bar-rav-azza» = true) ∧
    ((liability «abaye» False a s ∧ ¬liability «abaye» True a s) ↔ s ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold liability at *
  grind

theorem parallel (r : Prop) : (participant «rava-bar-rav-azza» = true) ∧
    ((liability «abaye» r False True ↔ ¬r) ∧ liability «abaye» r True True) := by
  refine ⟨by decide, ?_⟩
  unfold liability at *
  grind

end Talmud.SubstituteDilemma
