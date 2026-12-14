import VerifiedTalmud.Catalog
/-! 83b:10–11. Let k be the number of grounds. Two exceeds the single ground of the opposing view. Assume the Rabbis recognize one ground, as the reply about the word “male” implies. That count is an inference from their reply. -/
namespace Talmud.SimaiTwoGrounds
open Catalog

def paragraph10 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "רבי", "סימאי", "אומר", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "משתי", "מקומות", "מ\"ט", "דרבי", "סימאי", "אמר", "רבא", "בר", "המדורי", "אסברא", "לי", "(ויקרא", "יח,", "כב)", "ואת", "זכר", "לא", "תשכב", "משכבי", "אשה", "אי", "זהו", "זכר", "שיש", "בו", "שני", "משכבות", "הוי", "אומר", "זה", "אנדרוגינוס"]
def paragraph11 : List String := ["ורבנן", "אע\"ג", "דאית", "ביה", "שני", "משכבות", "את", "זכר", "כתיב"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 6).take 3 = ["רבי", "סימאי", "אומר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 9).take 6 = ["אנדרוגינוס", "חייבין", "עליו", "סקילה", "משתי", "מקומות"]) ∧
    (k = 2 → 1 < k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s r : Nat) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 46).take 7 = ["דאית", "ביה", "שני", "משכבות", "את", "זכר", "כתיב"]) ∧
    (s = 2 → r = 1 → s - r = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SimaiTwoGrounds
