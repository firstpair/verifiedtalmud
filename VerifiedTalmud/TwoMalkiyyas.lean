import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoMalkiyyas
open Catalog

/- SOURCE: Avodah Zarah 29a:14–15.
MODELING: Hanina's two lists have three rulings each. Under Pappa's alternative classification only the maidservant ruling moves from Malkiyyu to Malkiyya. Record the report through Pappa rather than merging the two similar names. -/

def transfer (p : Person) (firstCount : Nat) (secondCount : Nat) (reassigned : Nat) := p=«rav-pappa» ∧ reassigned=1 ∧ firstCount+reassigned=3 ∧ secondCount=3+reassigned

def attribution14 : List String := ["אמר", "רב", "חנינא", "בריה", "דרב", "איקא", "שפוד", "שפחות", "וגומות", "רב", "מלכיו", "בלורית", "אפר", "מקלה", "וגבינה", "רב", "מלכיה"]

def participant (p : Person) : Bool :=
  if p = «rav-hanina-b-rav-ika» then decide ((attribution14.drop 1).take 5 = ["רב", "חנינא", "בריה", "דרב", "איקא"]) else
  if p = «rav-malkiyu» then decide ((attribution14.drop 9).take 2 = ["רב", "מלכיו"]) else
  if p = «rav-malkiya» then decide ((attribution14.drop 15).take 2 = ["רב", "מלכיה"]) else
  false

abbrev maidservants (pappa : Bool) := if pappa then «rav-malkiya» else «rav-malkiyu»

theorem inventoryPreserved (firstCount : Nat) (secondCount : Nat) (reassigned : Nat) : (participant «rav-hanina-b-rav-ika» = true ∧
     participant «rav-malkiyu» = true ∧
     participant «rav-malkiya» = true ∧
     maidservants false ≠ maidservants true) ∧
    (transfer «rav-pappa» firstCount secondCount reassigned → firstCount+secondCount=6 ∧ secondCount=2*firstCount) := by
  refine ⟨by decide, ?_⟩
  unfold transfer at *
  grind

theorem reconstructingTheMove (firstCount : Nat) (secondCount : Nat) (reassigned : Nat) : (participant «rav-hanina-b-rav-ika» = true ∧
     participant «rav-malkiyu» = true ∧
     participant «rav-malkiya» = true ∧
     maidservants false ≠ maidservants true) ∧
    (firstCount+reassigned=3 → secondCount=3+reassigned → secondCount=2*firstCount → transfer «rav-pappa» firstCount secondCount reassigned) := by
  refine ⟨by decide, ?_⟩
  unfold transfer at *
  grind

end Talmud.TwoMalkiyyas
