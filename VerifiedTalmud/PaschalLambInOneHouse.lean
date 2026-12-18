import VerifiedTalmud.Catalog
/-! 86b:1. Count the groups eating it. “In one house shall it be eaten”. -/
namespace Talmud.PaschalLambInOneHouse
open Catalog

def words : List String := ["יכול", "יהא", "נאכל", "בשתי", "חבורות", "ת\"ל", "בבית", "אחד", "יאכל"]

abbrev valid2472 (groups : Nat) : Bool := groups == 1

theorem textualCase  :
    ((words.drop 0).take 5 = ["יכול", "יהא", "נאכל", "בשתי", "חבורות"]) ∧
    (valid2472 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ת\"ל", "בבית", "אחד", "יאכל"]) ∧
    (valid2472 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambInOneHouse
