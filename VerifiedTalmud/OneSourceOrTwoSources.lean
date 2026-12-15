import VerifiedTalmud.Catalog
/-! 35b:19–20. The flags mark the view that pure and impure blood come from one source and that the flow continued without a break. Rav holds one source, so the blood is impure wet and dry whatever the flow. Levi sets the mishna in a woman whose flow continued from the days of impurity; with two sources and no continuous flow the blood would not be impure. Levi here is the Amora, Levi ben Sisi. -/
namespace Talmud.OneSourceOrTwoSources
open Catalog

def paragraph19 : List String := ["קא", "ס\"ד", "דפסקה", "בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "מטמא", "לח", "ויבש", "אלא", "ללוי", "דאמר", "שני", "מעינות", "הן", "אמאי", "מטמא", "לח", "ויבש"]
def paragraph20 : List String := ["אמר", "לך", "לוי", "הכא", "במאי", "עסקינן", "בשופעת", "אי", "בשופעת", "מ\"ט", "דב\"ש", "קסברי", "ב\"ש", "מעין", "אחד", "הוא"]

def words : List String := paragraph19 ++ paragraph20
abbrev impureWetAndDry (oneSource continuousFlow : Bool) : Bool := oneSource || continuousFlow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["לרב", "דאמר"]) else
  if p = «levi-b-sisi» then decide ((words.drop 15).take 2 = ["ללוי", "דאמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 3).take 6 = ["בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא"]) ∧
    (impureWetAndDry true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 27).take 4 = ["הכא", "במאי", "עסקינן", "בשופעת"]) ∧
    (impureWetAndDry false true = true ∧ impureWetAndDry false false = false ∧ impureWetAndDry b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OneSourceOrTwoSources
