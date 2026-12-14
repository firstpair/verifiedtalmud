import VerifiedTalmud.Catalog
/-! 70a:19–20. The flags mark whether a view leaves the time of the rite unstated. The first question is addressed to Rabbi Eliezer alone. The second question is asked against both views together. -/
namespace Talmud.UnscheduledOfferingParts
open Catalog

def paragraph19 : List String := ["ותו", "פר", "העולה", "לרבי", "אליעזר", "דשייריה", "אימת", "עביד", "ליה"]
def paragraph20 : List String := ["ותו", "בין", "לרבי", "אליעזר", "בין", "לרבי", "עקיבא", "אימורי", "חטאת", "אימת", "עביד", "להו"]

def words : List String := paragraph19 ++ paragraph20
abbrev openFor (eliezer akiva : Bool) := eliezer && akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["לרבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 9 = ["ותו", "פר", "העולה", "לרבי", "אליעזר", "דשייריה", "אימת", "עביד", "ליה"]) ∧
    (openFor a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 12 = ["ותו", "בין", "לרבי", "אליעזר", "בין", "לרבי", "עקיבא", "אימורי", "חטאת", "אימת", "עביד", "להו"]) ∧
    (openFor a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnscheduledOfferingParts
