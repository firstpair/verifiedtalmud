import VerifiedTalmud.Catalog
/-! 105a:12–13. Take two threads and a width of three heddle eyes, as the baraita’s comparison states. Add the two in the heddle eyes to the one in the heddle. -/
namespace Talmud.HeddleCounts
open Catalog

def paragraph12 : List String := ["תניא", "אידך", "האורג", "ב'", "חוטין", "על", "הגס", "ועל", "האימרא", "חייב", "ר\"א", "אומר", "אפילו", "אחד", "ובשפה", "שני", "חוטין", "ברוחב", "שלשה", "בתי", "נירין", "חייב", "הא", "למה", "זה", "דומה", "לאורג", "צלצול", "קטן", "שני", "חוטין", "על", "רוחב", "ג'", "בתי", "נירין", "והאורג", "ב'", "חוטין", "על", "הגס", "ועל", "האימרא", "חייב", "סתמא", "כרבנן:"]
def paragraph13 : List String := ["העושה", "ב'", "בתי", "נירין", "כו':", "מאי", "[בנירין]", "אמר", "אביי", "תרתי", "בבתי", "נירא", "וחדא", "בנירא:", "בקירוס:", "מאי", "בקירוס", "אמר", "רב", "מצוביתא:"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 53).take 2 = ["אמר", "אביי"]) else
  if p = «rav» then decide ((words.drop 61).take 4 = ["מאי", "בקירוס", "אמר", "רב"]) else
  false

theorem textualCase (n w : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 6 = ["צלצול", "קטן", "שני", "חוטין", "על", "רוחב"]) ∧
    (n = 2 → w = 3 → n < w ∧ n + 1 = w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 55).take 5 = ["תרתי", "בבתי", "נירא", "וחדא", "בנירא:"]) ∧
    (a = 2 → b = 1 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HeddleCounts
