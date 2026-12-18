import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThornHeight
open Catalog
set_option autoImplicit false

def heightExemption (p : Person) (top thorns : Nat) :=
  p = «rav-pappa» ∧ thorns + 4 ≤ top

def attribution8 : List String := ["אמר", "רבא", "ד'", "אמות", "שאמרו", "דפטור", "אפילו", "בשדה", "קוצים", "אמר", "רב", "פפא", "ומשפת", "קוצים", "ולמעלה", "ד'", "אמות"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution8.drop 1).take 1 = ["רבא"]) else
  false

theorem difference (t h : Nat) :
    (participant «rava» = true) ∧
    ((4 ≤ t ∧ ¬heightExemption «rav-pappa» t h) ↔ 4 ≤ t ∧ t-4 < h) := by
  refine ⟨by decide, ?_⟩
  unfold heightExemption at *
  grind

theorem shift (t h k : Nat) :
    (participant «rava» = true) ∧
    (heightExemption «rav-pappa» (t+k) (h+k) ↔ heightExemption «rav-pappa» t h) := by
  refine ⟨by decide, ?_⟩
  unfold heightExemption at *
  grind

end Talmud.ThornHeight
