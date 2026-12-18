import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EruvScopeLimit
open Catalog

/- SOURCE: Eruvin 81b:14–16.
MODELING: Rav Yehuda restricts Shmuel's standing preference for Yehuda to acquisition of eruvin. Exclusion from the preference does not imply rejection of a partition ruling. -/

def restricted (p : Person) (acquisition : Prop) (follows : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (acquisition → follows)

def expanded (acquisition : Prop) (partition : Prop) (follows : Prop) := (acquisition ∨ partition) → follows

def attribution14 : List String := ["אמר", "רבי", "יהודה", "בד\"א", "וכו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יהודה", "ולא", "עוד", "אלא", "כל", "מקום", "ששנה", "רבי", "יהודה", "בעירובין", "הלכה", "כמותו"]
def attribution15 : List String := ["אמר", "ליה", "רב", "חנא", "בגדתאה", "לרב", "יהודה", "אמר", "שמואל", "אפילו", "במבוי", "שניטלו", "קורותיו", "או", "לחייו"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution14.drop 9).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution14.drop 11).take 2 = ["כרבי", "יהודה"]) else
  if p = «rav-hana-of-baghdad» then decide ((attribution15.drop 2).take 3 = ["רב", "חנא", "בגדתאה"]) else
  false

theorem extraCommitment (acquisition : Prop) (partition : Prop) (follows : Prop) : (participant «shmuel-(amora)» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-hana-of-baghdad» = true) ∧
    (restricted «rav-yehudah-b-yechezkel» acquisition follows ∧ ¬expanded acquisition partition follows ↔ partition ∧ ¬acquisition ∧ ¬follows) := by
  refine ⟨by decide, ?_⟩
  unfold restricted expanded at *
  grind

theorem freedomOutsideTheRule (acquisition : Prop) : (participant «shmuel-(amora)» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-hana-of-baghdad» = true) ∧
    (restricted «rav-yehudah-b-yechezkel» acquisition True ∧ restricted «rav-yehudah-b-yechezkel» acquisition False ↔ ¬acquisition) := by
  refine ⟨by decide, ?_⟩
  unfold restricted at *
  grind

end Talmud.EruvScopeLimit
