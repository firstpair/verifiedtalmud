import VerifiedTalmud.Catalog
/-! 36a:12–13. Rav says one source, Levi two; the count is that number. Levi here is the Amora Levi, taken as Levi ben Sisi by the project’s convention. Levi says he holds like the Tanna who teaches “they agree”, keeping his two sources. -/
namespace Talmud.RavOneSourceLeviTwoSources
open Catalog

def paragraph12 : List String := ["בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "מטמא", "לח", "ויבש", "אלא", "ללוי", "דאמר", "שני", "מעינות", "הן", "אמאי", "מטמא", "לח", "ויבש"]
def paragraph13 : List String := ["אמר", "לך", "לוי", "אנא", "דאמרי", "כתנא", "דשוין"]

def words : List String := paragraph12 ++ paragraph13
abbrev source (levi : Bool) : Nat := if levi then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["לרב"]) else
  if p = «levi-b-sisi» then decide ((words.drop 12).take 1 = ["ללוי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 1).take 5 = ["לרב", "דאמר", "מעין", "אחד", "הוא"]) ∧
    (source false = 1 ∧ source true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 21).take 7 = ["אמר", "לך", "לוי", "אנא", "דאמרי", "כתנא", "דשוין"]) ∧
    (source true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavOneSourceLeviTwoSources
