import VerifiedTalmud.Catalog
/-! 3b:6–7. The flags record what each ruling says on the same point. Rabbi Yoḥanan follows the unattributed Mishnah, so a difficulty arises only when two such passages differ. -/
namespace Talmud.UnattributedMishnahRule
open Catalog

def paragraph6 : List String := ["אי", "הכי", "קשיא", "דר'", "יוחנן", "אדרבי", "יוחנן"]
def paragraph7 : List String := ["דאמר", "רבי", "יוחנן", "הלכה", "כסתם", "משנה"]

def words : List String := paragraph6 ++ paragraph7
abbrev consistent (first second : Bool) := first == second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אי", "הכי", "קשיא"]) ∧
    (consistent a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["הלכה", "כסתם", "משנה"]) ∧
    (consistent s s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UnattributedMishnahRule
