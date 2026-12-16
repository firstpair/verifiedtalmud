import VerifiedTalmud.Catalog
/-! 94a:3. The narrative distinguishes reciting Shema from using a substitute where scriptural recitation is excluded. The flags record which utterance is made and do not assess efficacy. The quoted formula occupies the branch where reciting Shema is inappropriate. The separate nonverbal option is outside this test. -/
namespace Talmud.AlternativeResponsesInTheFearPassage
open Catalog

def words : List String := ["מאי", "תקנתיה", "לינשוף", "מדוכתיה", "ארבעה", "גרמידי", "אי", "נמי", "ליקרי", "קרית", "שמע", "ואי", "קאי", "במקום", "הטנופת", "לימא", "הכי", "עיזא", "דבי", "טבחא", "שמינא", "מינאי"]

abbrev speech823 (unsuitable shema formula : Bool) := if unsuitable then formula else shema

theorem textualCase (s f : Bool) :
    ((words.drop 6).take 5 = ["אי", "נמי", "ליקרי", "קרית", "שמע"] ∧
     (words.drop 11).take 6 = ["ואי", "קאי", "במקום", "הטנופת", "לימא", "הכי"]) ∧
    (speech823 true s f ≠ speech823 false s f ↔ s ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 15).take 7 = ["לימא", "הכי", "עיזא", "דבי", "טבחא", "שמינא", "מינאי"]) ∧
    (speech823 true false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AlternativeResponsesInTheFearPassage
