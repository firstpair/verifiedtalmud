import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ElevatedBedDomain
open Catalog
set_option autoImplicit false

def explanation (p : Person) (o h c v g : Prop) := p=«rava» ∧ ((g ↔ o ∧ ((h ∧ ¬c) ∨ v)))

def attribution3 : List String := ["תניא", "נמי", "הכי", "רבי", "אליעזר", "אומר", "במטה", "שלו", "אינה", "מגורשת", "במטה", "שלה", "מגורשת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution3.drop 3).take 2 = ["רבי", "אליעזר"]) else
  false

theorem independent (o h c v g : Prop) (k : explanation «rava» o h c v g) (l : h) (m : ¬c) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((g ↔ o)) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

theorem necessity (o h c v g : Prop) (k : explanation «rava» o h c v g) (l : g) (m : ¬v) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (o ∧ h ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

end Talmud.ElevatedBedDomain
