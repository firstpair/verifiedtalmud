import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ProposedAlleyCap
open Catalog

/- SOURCE: Eruvin 10a:11–14.
MODELING: Use thirds of a cubit. Compare the ten-cubit rule with the proposed ceiling under Yehuda. The ceiling is challenged, not settled. -/

def ordinary (width : Nat) := width≤30

def proposal (p : Person) (width : Nat) := p=«rabbi-yehudah-b-ilai» ∧ width≤40

def attribution11 : List String := ["והרחב", "מעשר", "ימעט:", "אמר", "אביי", "תנא", "והרחב", "מעשר", "ימעט", "ר'", "יהודה", "אומר", "אינו", "צריך", "למעט", "ועד", "כמה"]
def attribution12 : List String := ["סבר", "רב", "אחי", "קמיה", "דרב", "יוסף", "למימר", "עד", "שלש", "עשרה", "אמה", "ושליש", "וקל", "וחומר", "מפסי", "ביראות"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution11.drop 3).take 3 = ["אמר", "אביי", "תנא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution12.drop 3).take 3 = ["קמיה", "דרב", "יוסף"]) else
  false

theorem extraRange (width : Nat) : (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (proposal «rabbi-yehudah-b-ilai» width ∧ ¬ordinary width ↔ 31≤width ∧ width≤40) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary proposal at *
  grind

theorem whatTheReversalMustChange (width : Nat) : (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (40<width → ∀ n : Nat, ordinary (width-n) → 11≤n) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary at *
  grind

end Talmud.ProposedAlleyCap
