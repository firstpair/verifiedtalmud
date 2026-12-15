import VerifiedTalmud.Catalog
/-! 86a:11–12. Use the first coordinate for the disputed status of the offspring. Compare a bare bill with the defects listed in the mishna under the Rabbis’ view. The second coordinate records the requirement to leave the subsequent husband. The reply distinguishes the bare bill even when the first coordinate agrees. -/
namespace Talmud.TwoConsequencesOfTheBareBill
open Catalog

def paragraph11 : List String := ["הניחא", "לרבי", "מאיר", "(דאמר", "כל", "המשנה", "ממטבע", "שטבעו", "חכמים", "בגיטין", "הולד", "ממזר)", "אלא", "לרבנן", "מאי", "איכא", "למימר"]
def paragraph12 : List String := ["התם", "תצא", "הכא", "לא", "תצא"]

def words : List String := paragraph11 ++ paragraph12
abbrev consequences (meir bare : Bool) := (meir && bare, bare)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["אלא", "לרבנן", "מאי", "איכא", "למימר"]) ∧
    ((consequences false b).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 5 = ["התם", "תצא", "הכא", "לא", "תצא"]) ∧
    ((consequences false true).1 = (consequences false false).1 ∧ (consequences false true).2 ≠ (consequences false false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoConsequencesOfTheBareBill
