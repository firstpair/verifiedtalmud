import VerifiedTalmud.Catalog
/-! 42a:8. The first flag marks a Torah scholar entering a house, the second that he is welcomed there. A blessing follows at once. The Lord blessed the Egyptian’s house because of Joseph, the scholar in that house. -/
namespace Talmud.BlessingFollowsTheScholar
open Catalog

def words : List String := ["אמר", "אביי", "אף", "אנו", "נאמר", "תכף", "לתלמידי", "חכמים", "ברכה", "שנאמר", "(בראשית", "ל,", "כז)", "ויברכני", "ה'", "בגללך", "איבעית", "אימא", "מהכא", "שנאמר", "(בראשית", "לט,", "ה)", "ויברך", "ה'", "את", "בית", "המצרי", "בגלל", "יוסף:"]

abbrev blessed (scholarEnters welcomed : Bool) : Bool := scholarEnters && welcomed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «joseph» then decide ((words.drop 29).take 1 = ["יוסף:"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 5).take 4 = ["תכף", "לתלמידי", "חכמים", "ברכה"]) ∧
    (blessed true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 25).take 5 = ["את", "בית", "המצרי", "בגלל", "יוסף:"]) ∧
    (blessed s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlessingFollowsTheScholar
