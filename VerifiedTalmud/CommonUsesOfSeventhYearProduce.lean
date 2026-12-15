import VerifiedTalmud.Catalog
/-! 40b:1–2. Record the contrast between an ordinary need and a use particular to the ill. Compare the baraita’s list to the two positions, treating the omission as significant within these five uses. -/
namespace Talmud.CommonUsesOfSeventhYearProduce
open Catalog

def paragraph1 : List String := ["מרבה", "אני", "את", "הכבוסה", "ששוה", "בכל", "אדם", "ומוציא", "את", "המלוגמא", "שאינה", "שוה", "לכל", "אדם"]
def paragraph2 : List String := ["מאן", "תנא", "להא", "דת\"ר", "לאכלה", "ולא", "למלוגמא", "לאכלה", "ולא", "לזילוף", "לאכלה", "ולא", "לעשות", "ממנה", "אפיקטויזין", "כמאן", "כר'", "יוסי", "דאי", "רבנן", "הא", "איכא", "נמי", "משרה", "וכבוסה"]

def words : List String := paragraph1 ++ paragraph2
inductive Use where | laundry | soaking | remedy | fragrance | emetic deriving DecidableEq
abbrev excludes (yose : Bool) (u : Use) := match u with
  | .laundry | .soaking => !yose
  | _ => true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 30).take 2 = ["כר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 14 = ["מרבה", "אני", "את", "הכבוסה", "ששוה", "בכל", "אדם", "ומוציא", "את", "המלוגמא", "שאינה", "שוה", "לכל", "אדם"]) ∧
    (excludes true .laundry = false ∧ excludes true .remedy = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Use) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 6 = ["לאכלה", "ולא", "למלוגמא", "לאכלה", "ולא", "לזילוף"] ∧
     (words.drop 32).take 7 = ["דאי", "רבנן", "הא", "איכא", "נמי", "משרה", "וכבוסה"]) ∧
    (excludes false u ≠ excludes true u ↔ u = .soaking ∨ u = .laundry) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CommonUsesOfSeventhYearProduce
