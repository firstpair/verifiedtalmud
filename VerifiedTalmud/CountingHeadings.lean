import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CountingHeadings
open Catalog
set_option autoImplicit false

def headings (p : Person) (s o : Nat) := p=«rav-bivi-b-abaye» ∧ (s+1=36 ∧ o=s+2)

def attribution7 : List String := ["רב", "אחא", "בריה", "דרב", "איקא", "רמי", "דיליה", "אדיליה", "מי", "אמר", "רב", "ביבי", "בר", "אביי", "הכי", "שם", "שבת", "קתני", "ושם", "עבודת", "כוכבים", "קתני", "והאיתמר", "המעלה", "אברי", "פנים", "בחוץ", "חייב", "אברי", "חוץ", "בחוץ", "חייב"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((attribution7.drop 0).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem split (s o : Nat) (x : headings «rav-bivi-b-abaye» s o) : (participant «rav-aha-b-rav-iqa» = true) ∧
    (s=35 ∧ o=37 ∧ o-36=1) := by
  refine ⟨by decide, ?_⟩
  unfold headings at *
  grind

theorem compensate (s o k : Nat) (x : headings «rav-bivi-b-abaye» s o) : (participant «rav-aha-b-rav-iqa» = true) ∧
    ((o-k=36 ↔ k=1) ∧ (s+k=36 ↔ k=1)) := by
  refine ⟨by decide, ?_⟩
  unfold headings at *
  grind

end Talmud.CountingHeadings
