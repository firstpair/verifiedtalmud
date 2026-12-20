import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AvtolemosAndTheEruv
import VerifiedTalmud.TestimonyAndEndorsement
import VerifiedTalmud.AvtolemosAndTheEtrog
/-! 40a:2. Compare Eruvin 35a and 36a, Rosh Hashanah 15a and Sukkah 40a. The five-word formula is constant across two subjects. The match supports a shared index entry without supplying a family relationship. Compare the four words of the rule itself and then the last four words of the decision. The third word of the rule changes from לקיטתו to לקיטה. The two closing pairs agree. -/
namespace Talmud.TheFourReportsOfFiveElders
open Catalog

def words : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "א\"ר", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "אתרוג", "אחר", "לקיטה", "למעשר", "ורבותינו", "נמנו", "באושא", "ואמרו", "בין", "למעשר", "בין", "לשביעית"]


def formula := (words.drop 8).take 5
def allFour := [AvtolemosAndTheEruv.chain, TestimonyAndEndorsement.formula,
                AvtolemosAndTheEtrog.formula, formula]
def etrog := (words.drop 13).take 4
def other := (AvtolemosAndTheEtrog.words.drop 11).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «avtolemos-five-elders» then decide ((words.drop 8).take 1 = ["אבטולמוס"]) else
  false

theorem allFourReports :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 7).take 10 = ["יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "אתרוג", "אחר", "לקיטה", "למעשר"]) ∧
    (allFour = List.replicate 4 formula ∧ formula.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem singleVariation :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 13).take 12 = ["אתרוג", "אחר", "לקיטה", "למעשר", "ורבותינו", "נמנו", "באושא", "ואמרו", "בין", "למעשר", "בין", "לשביעית"]) ∧
    (etrog.take 2 = other.take 2 ∧ etrog[2]? ≠ other[2]? ∧ etrog.drop 3 = other.drop 3 ∧ words.drop 21 = AvtolemosAndTheEtrog.words.drop 21) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourReportsOfFiveElders
