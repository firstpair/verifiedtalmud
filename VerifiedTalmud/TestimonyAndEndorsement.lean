import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AvtolemosAndTheEruv
/-! 36a:4. The testimony formula agrees with Eruvin 35a. Compare its immediate continuation as well. This is a check on the quotation that motivates the proposed solution. Model only the proposed distinction between Yose’s view and the testimony he passes on. Test the extra assumption that reporting a position commits him to it. -/
namespace Talmud.TestimonyAndEndorsement
open Catalog

def words : List String := ["ואיבעית", "אימא", "הא", "דידיה", "הא", "דרביה", "דיקא", "נמי", "דקתני", "א\"ר", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "שספק", "עירוב", "כשר", "ש\"מ"]


def formula := (words.drop 11).take 5
def consistent (identify own reported : Bool) := !identify || (own == reported)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 1 = ["יוסי"]) else
  if p = «avtolemos-five-elders» then decide ((words.drop 11).take 1 = ["אבטולמוס"]) else
  false

theorem preciseQuotation :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 6).take 13 = ["דיקא", "נמי", "דקתני", "א\"ר", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "שספק", "עירוב", "כשר"]) ∧
    (formula = AvtolemosAndTheEruv.chain ∧ (words.drop 16).take 3 ≠ (AvtolemosAndTheEruv.words.drop 16).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem onePossibleResolution (i a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 0).take 6 = ["ואיבעית", "אימא", "הא", "דידיה", "הא", "דרביה"] ∧
     (words.drop 10).take 9 = ["יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "שספק", "עירוב", "כשר"]) ∧
    ((consistent i false true = true ↔ i = false) ∧ (consistent true a b = true ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> cases b <;> decide

end Talmud.TestimonyAndEndorsement
