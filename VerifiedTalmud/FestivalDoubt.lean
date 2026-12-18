import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FestivalDoubt
open Catalog

/- SOURCE: Beitzah 4b:6–8.
MODELING: Rav allows the egg on the other Diaspora festival day. Compare the double stringency attributed to Rav Asi under uncertainty. Use the same Rav Asi entry as at 4b:9. Model the two actions as opposite consequences of certainty about one sanctity. -/

def certain (one forbids separates : Prop) := (forbids ↔ one) ∧ (separates ↔ ¬one)
def egg (p : Person) (forbids : Prop) := p=rav ∧ ¬forbids

def attribution6 : List String := ["אתמר", "שני", "ימים", "טובים", "של", "גליות", "רב", "אמר", "נולדה", "בזה", "מותרת", "בזה", "ורב", "אסי", "אמר", "נולדה", "בזה", "אסורה", "בזה"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution6.drop 12).take 2 = ["ורב", "אסי"]) else
  false

theorem distinctDays (o f s : Prop) (h : certain o f s) (k : egg rav f) : (participant «rav-assi» = true) ∧
    (¬o ∧ s) := by
  refine ⟨by decide, ?_⟩
  unfold certain egg at *
  grind

theorem bothStrict (o f s : Prop) (h : certain o f s) (k : egg rav f) : (participant «rav-assi» = true) ∧
    (¬∃ t, certain t (¬f) s) := by
  refine ⟨by decide, ?_⟩
  unfold certain egg at *
  grind

end Talmud.FestivalDoubt
