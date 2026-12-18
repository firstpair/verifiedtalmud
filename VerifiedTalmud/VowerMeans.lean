import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VowerMeans
open Catalog
set_option autoImplicit false

def offer (p : Person) (v s : Prop) := p=«rabbi-yitzhak» ∧ (v ∧ s)

def attribution18 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "ואין", "ידו", "משגת", "לרבות", "את", "הנודר"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution18.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem valuation (v s : Prop) : (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((v ∧ ¬offer «rabbi-yitzhak» v s) ↔ v ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold offer at *
  grind

theorem sponsor (v s : Prop) (x : s) : (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((offer «rabbi-yitzhak» v s ↔ v) ∧ ¬offer «rabbi-yitzhak» False s) := by
  refine ⟨by decide, ?_⟩
  unfold offer at *
  grind

end Talmud.VowerMeans
