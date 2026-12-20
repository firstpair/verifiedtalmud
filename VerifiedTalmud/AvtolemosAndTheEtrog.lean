import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AvtolemosAndTheEruv
/-! 15a:13. Compare Avtolemos in Eruvin 35a and here. The same formula introduces a ruling on fruit where the other report concerns a doubtful eruv. Neither account names the five elders individually. Count express mention of the picking rule only. Its absence from a report leaves room for other views on the Sabbatical year. Assume budding cannot come after picking. Compare year numbers only, leaving the calendar boundary itself fixed. -/
namespace Talmud.AvtolemosAndTheEtrog
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "אמר", "רבי", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "אתרוג", "אחר", "לקיטתו", "למעשר", "ורבותינו", "נמנו", "באושא", "ואמרו", "אחר", "לקיטתו", "בין", "למעשר", "בין", "לשביעית"]


def formula := (words.drop 6).take 5
def mentions (usha sabbatical : Bool) := usha || !sabbatical
def year (picked budded : Nat) (usePicking : Bool) :=
  if usePicking then picked else budded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["רבי", "יוסי"]) else
  if p = «avtolemos-five-elders» then decide ((words.drop 6).take 1 = ["אבטולמוס"]) else
  false

theorem differentSubject :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 3).take 12 = ["אמר", "רבי", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "אתרוג", "אחר", "לקיטתו", "למעשר"]) ∧
    (formula = AvtolemosAndTheEruv.chain ∧ (words.drop 11).take 4 ≠ (AvtolemosAndTheEruv.words.drop 15).take 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem scopeAtUsha (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 11).take 14 = ["אתרוג", "אחר", "לקיטתו", "למעשר", "ורבותינו", "נמנו", "באושא", "ואמרו", "אחר", "לקיטתו", "בין", "למעשר", "בין", "לשביעית"]) ∧
    (mentions true s = true ∧ (mentions true s ≠ mentions false s ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem boundaryBetweenYears (p b : Nat) :
    (inPassage «avtolemos-five-elders» = true ∧
     (words.drop 11).take 4 = ["אתרוג", "אחר", "לקיטתו", "למעשר"]) ∧
    (b ≤ p → (year p b true ≠ year p b false ↔ b < p)) := by
  refine ⟨by decide, ?_⟩
  simp [year] <;> omega

end Talmud.AvtolemosAndTheEtrog
