import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69b:7. Compare the two written numbers as counts only. The passage distinguishes varieties. The arithmetic implies no equivalence of substances or medical effect. Check divisibility of the numbers reported in the text. The second count cannot be a whole number of hundreds. -/
namespace Talmud.TheDaughterOfRavAshiInGittin
open Catalog

def words : List String := ["לכאב", "מעי", "ליתי", "תלת", "מאה", "פלפלי", "אריכתא", "וכל", "יומי", "נשתי", "מאה", "מינייהו", "בחמרא", "רבין", "דמן", "נרש", "עבד", "לה", "לברתיה", "דרב", "אשי", "מאה", "וחמשין", "מהני", "דידן", "ואתסיא"]


def designation := (words.drop 18).take 3
def equalParts (n : Nat) := 100*n

def inPassage (p : Person) : Bool :=
  if p = «ravin-of-neresh» then decide ((words.drop 13).take 3 = ["רבין", "דמן", "נרש"]) else
  if p = «daughter-of-rav-ashi» then decide ((words.drop 18).take 3 = ["לברתיה", "דרב", "אשי"]) else
  false

theorem numbersInTheReport (n : Nat) :
    (inPassage «ravin-of-neresh» = true ∧
     inPassage «daughter-of-rav-ashi» = true ∧
     (words.drop 3).take 4 = ["תלת", "מאה", "פלפלי", "אריכתא"] ∧
     (words.drop 13).take 12 = ["רבין", "דמן", "נרש", "עבד", "לה", "לברתיה", "דרב", "אשי", "מאה", "וחמשין", "מהני", "דידן"]) ∧
    (150 + n = 300 ↔ n = 150) := by
  refine ⟨by decide, ?_⟩
  omega

theorem differentPartitions (n : Nat) :
    (inPassage «ravin-of-neresh» = true ∧
     inPassage «daughter-of-rav-ashi» = true ∧
     (words.drop 3).take 2 = ["תלת", "מאה"] ∧
     (words.drop 7).take 5 = ["וכל", "יומי", "נשתי", "מאה", "מינייהו"] ∧
     (words.drop 21).take 4 = ["מאה", "וחמשין", "מהני", "דידן"]) ∧
    ((equalParts n = 300 ↔ n = 3) ∧ equalParts n ≠ 150) := by
  refine ⟨by decide, ?_⟩
  unfold equalParts
  omega

end Talmud.TheDaughterOfRavAshiInGittin
