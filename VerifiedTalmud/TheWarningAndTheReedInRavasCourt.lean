import VerifiedTalmud.Catalog
/-! 29a:10–11. The answer invokes the reed in Rava’s court as an alternative rationale. The earlier question proposes a risk from private meanings. Restrict the comparison to the two proposed grounds. When the second is present, the warning is explained either way. -/
namespace Talmud.TheWarningAndTheReedInRavasCourt
open Catalog

def paragraph10 : List String := ["וכי", "תימא", "בתר", "פומיה", "אזלינן", "ולא", "אזלינן", "בתר", "דעתיה", "והא", "תניא", "כשמשביעין", "אותו", "אומרים", "לו", "הוי", "יודע", "שלא", "על", "דעתך", "אנו", "משביעין", "אותך", "אלא", "על", "דעתנו", "ועל", "דעת", "ב\"ד", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "דלמא", "איסקונדרי", "יהיב", "ליה", "ואסיק", "להו", "זוזי", "דכי", "קא", "משתבע", "אדעתיה", "דידיה", "קא", "משתבע"]
def paragraph11 : List String := ["לא", "התם", "משום", "קניא", "דרבא"]

def words : List String := paragraph10 ++ paragraph11
abbrev judge := «rava»
abbrev justifies (privateMeaning misleadingAction : Bool) := privateMeaning || misleadingAction

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 52).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 17).take 12 = ["שלא", "על", "דעתך", "אנו", "משביעין", "אותך", "אלא", "על", "דעתנו", "ועל", "דעת", "ב\"ד"] ∧
     (words.drop 48).take 5 = ["לא", "התם", "משום", "קניא", "דרבא"]) ∧
    (judge = «rava» ∧ justifies false true = true ∧ justifies true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 3 = ["לאו", "משום", "דאמרינן"] ∧
     (words.drop 48).take 5 = ["לא", "התם", "משום", "קניא", "דרבא"]) ∧
    (justifies true a = justifies false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheWarningAndTheReedInRavasCourt
