import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100a:5–7. The first flag says the damage was done by hand, the second that it was only caused indirectly. Rabbi Il’a in Rav’s name limits the mishna to a judge who took and gave the money with his own hand. The numbers are the value of the wool and the value the dye added. The dyer pays the value of the wool; but he too acted with his hands. -/
namespace Talmud.ErringJudgeAndTheDyer
open Catalog

def paragraph5 : List String := ["דתנן", "דן", "את", "הדין", "זיכה", "את", "החייב", "חייב", "את", "הזכאי", "טימא", "את", "הטהור", "טיהר", "את", "הטמא", "מה", "שעשה", "עשוי", "וישלם", "מביתו"]
def paragraph6 : List String := ["הא", "איתמר", "עלה", "אמר", "רבי", "אילעא", "אמר", "רב", "והוא", "שנטל", "ונתן", "ביד"]
def paragraph7 : List String := ["אלא", "הא", "ר'", "מאיר", "דתנן", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום", "ר'", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו", "התם", "קא", "עביד", "בידים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableForAct (byHand : Bool) (indirect : Bool) : Bool := byHand
abbrev owes (woolValue dyeAdded : Nat) : Nat := woolValue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 24).take 3 = ["אמר", "רבי", "אילעא"]) else
  if p = «rav» then decide ((words.drop 27).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-meir» then decide ((words.drop 46).take 3 = ["ר'", "מאיר", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 4 = ["והוא", "שנטל", "ונתן", "ביד"]) ∧
    (liableForAct true i = true ∧ liableForAct false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w d : Nat) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 46).take 7 = ["ר'", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו"]) ∧
    (owes w d = w ∧ owes 10 4 = 10) := by
  refine ⟨by decide, ?_⟩
  unfold owes
  omega

end Talmud.ErringJudgeAndTheDyer
