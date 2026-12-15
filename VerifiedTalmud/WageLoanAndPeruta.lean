import VerifiedTalmud.Catalog
/-! 99b:5. Positions: 0 the first tanna, 1 Rabbi Natan, 2 Rabbi Yehuda HaNasi. Issue 1 is a wage, issue 2 a loan and a peruta. Between positions 1 and 2 the difference is a loan and a peruta. -/
namespace Talmud.WageLoanAndPeruta
open Catalog

def words : List String := ["(מאי", "איכא)", "בין", "ת\"ק", "לרבי", "נתן", "איכא", "בינייהו", "שכירות", "בין", "רבי", "נתן", "לר'", "יהודה", "הנשיא", "איכא", "בינייהו", "מלוה", "ופרוטה"]

abbrev issue (x y : Nat) : Nat := if x + y = 1 then 1 else if x + y = 3 then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 2 = ["לרבי", "נתן"]) else
  if p = «rabi» then decide ((words.drop 13).take 2 = ["יהודה", "הנשיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 3 = ["איכא", "בינייהו", "שכירות"]) ∧
    (issue 0 1 = 1 ∧ issue 1 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 17).take 2 = ["מלוה", "ופרוטה"]) ∧
    (issue 1 2 = 2 ∧ issue 2 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WageLoanAndPeruta
