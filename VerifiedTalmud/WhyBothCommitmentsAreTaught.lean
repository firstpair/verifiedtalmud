import VerifiedTalmud.Catalog
/-! 24b:4–6. Compare Meir’s stated permission with a possible concession when the decision depends on oneself. If only the self-dependent case were taught, a concession in the other case could remain possible. -/
namespace Talmud.WhyBothCommitmentsAreTaught
open Catalog

def paragraph4 : List String := ["תנא", "תולה", "בדעת", "אחרים", "ותנא", "תולה", "בדעת", "עצמו"]
def paragraph5 : List String := ["וצריכא", "דאי", "תנא", "תולה", "בדעת", "אחרים", "בהא", "קאמר", "ר'", "מאיר", "דמצי", "הדר", "ביה", "משום", "דלא", "גמר", "ומקני", "דאמר", "מי", "יימר", "דמזכי", "ליה", "אבל", "תולה", "בדעת", "עצמו", "אימא", "מודי", "להו", "לרבנן"]
def paragraph6 : List String := ["ואי", "אשמעינן", "בהא", "בהא", "קאמרי", "רבנן", "אבל", "בההיא", "אימא", "מודו", "ליה", "רבנן", "לר'", "מאיר", "צריכא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev retreats (meir others restrictMeir restrictRabbis : Bool) := if meir then others || !restrictMeir else others && restrictRabbis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 10 = ["תולה", "בדעת", "אחרים", "בהא", "קאמר", "ר'", "מאיר", "דמצי", "הדר", "ביה"] ∧
     (words.drop 30).take 8 = ["אבל", "תולה", "בדעת", "עצמו", "אימא", "מודי", "להו", "לרבנן"]) ∧
    (retreats true true r false = true ∧ retreats true false r false = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 9 = ["בהא", "קאמרי", "רבנן", "אבל", "בההיא", "אימא", "מודו", "ליה", "רבנן"]) ∧
    (retreats false false false r = false ∧ retreats false true false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhyBothCommitmentsAreTaught
