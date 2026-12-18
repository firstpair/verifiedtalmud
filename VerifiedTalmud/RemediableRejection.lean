import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RemediableRejection
open Catalog

/- SOURCE: Menachot 59b:19–21.
MODELING: Compare Ashi’s general implication to the examples attributed to Yehuda. Other denotes rejection in a distinct nonremediable case. No converse or universal validity is assumed. -/

def principle (p : Person) (repair : Prop) (rejected : Prop) := p=«rav-ashi» ∧ (repair → ¬rejected)

def cases (p : Person) (repair : Prop) (rejected : Prop) (other : Prop) := p=«rabbi-yehudah-b-ilai» ∧ other ∧ repair ∧ ¬rejected

def attribution20 : List String := ["אמר", "רב", "אדא", "כוותיה", "דרב", "אשי", "מסתברא", "דמאן", "שמעת", "ליה", "דאית", "ליה", "דחויין", "רבי", "יהודה", "היא", "דתנן", "ועוד", "אמר", "רבי", "יהודה", "נשפך", "הדם", "ימות", "המשתלח", "מת", "המשתלח", "ישפך", "הדם"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-remediable-rejection» then decide ((attribution20.drop 1).take 2 = ["רב", "אדא"]) else
  false

theorem compatibleContrasts (repair : Prop) (rejected : Prop) (other : Prop) : (participant «rav-adda-remediable-rejection» = true) ∧
    (cases «rabbi-yehudah-b-ilai» repair rejected other → principle «rav-ashi» repair rejected ∧ ¬(¬other ∧ ¬rejected)) := by
  refine ⟨by decide, ?_⟩
  unfold principle cases at *
  grind

theorem undecidedConverse (other : Prop) : (participant «rav-adda-remediable-rejection» = true) ∧
    (other → principle «rav-ashi» False True ∧ principle «rav-ashi» False False) := by
  refine ⟨by decide, ?_⟩
  unfold principle at *
  grind

end Talmud.RemediableRejection
