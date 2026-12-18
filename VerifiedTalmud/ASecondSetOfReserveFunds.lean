import VerifiedTalmud.Catalog
/-! 24a:1. The end of 23b supplies Shimon and the single set. The aligned English identifies Ami and explains the second set as a reserve. Compare the suggested limitation with its rejection. True denotes allocation to communal gift offerings. The register follows the aligned explanation of the abbreviated conclusion. -/
namespace Talmud.ASecondSetOfReserveFunds
open Catalog

def words : List String := ["אבל", "בתרי", "סדרי", "לא", "קמ\"ל"]

abbrev surplus1238 (twoSets taught : Bool) := !twoSets || taught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 1 = ["קמ\"ל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["אבל", "בתרי", "סדרי", "לא"]) else
  false

theorem textualCase (two : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["אבל", "בתרי", "סדרי", "לא", "קמ\"ל"]) ∧
    (surplus1238 two false ≠ surplus1238 two true ↔ two = true) := by
  refine ⟨by decide, ?_⟩
  cases two <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["אבל", "בתרי", "סדרי", "לא", "קמ\"ל"]) ∧
    (surplus1238 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ASecondSetOfReserveFunds
