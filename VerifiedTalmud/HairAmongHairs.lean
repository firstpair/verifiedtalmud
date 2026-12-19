import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 119b:22–23. This alternative reading uses Rabbi Ela’s example of an awn among awns to explain how a group can function as a handle. Keeping grouping fixed, the model transfers the same criterion to hair. It excludes the isolated hair from this explanation. -/
namespace Talmud.HairAmongHairs
open Catalog

def paragraph22 : List String := ["ואיבעית", "אימא", "כוליה", "משום", "יד", "כדאמר", "רבי", "אלעא", "במלאי", "שבין", "המלאים"]
def paragraph23 : List String := ["הכא", "נמי", "בנימא", "שבין", "הנימין"]

def words : List String := paragraph22 ++ paragraph23
inductive Appendage where
  | awn | hair
  deriving DecidableEq
def servesAsHandle (_ : Appendage) (inBunch : Bool) := inBunch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 6).take 2 = ["רבי", "אלעא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 3).take 8 = ["משום", "יד", "כדאמר", "רבי", "אלעא", "במלאי", "שבין", "המלאים"]) ∧
    (servesAsHandle .awn true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (grouped : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 11).take 5 = ["הכא", "נמי", "בנימא", "שבין", "הנימין"]) ∧
    (servesAsHandle .hair grouped = servesAsHandle .awn grouped ∧ servesAsHandle .hair false = false) := by
  refine ⟨by decide, ?_⟩
  cases grouped <;> decide

end Talmud.HairAmongHairs
