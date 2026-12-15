import VerifiedTalmud.Catalog
/-! 33a:1. Compare elapsed years between starts of cycles. Each seven-by-seven block has one separate year under the Rabbis. For Yehudah the fiftieth year already begins the next block, leaving 49 years between starts. -/
namespace Talmud.TheOverlapOfJubileeAndSabbaticalCounting
open Catalog

def words : List String := ["הניחא", "לרבנן", "דאמרי", "שנת", "חמשים", "אינה", "מן", "המנין", "אלא", "לרבי", "יהודה", "דאמר", "שנת", "חמשים", "עולה", "לכאן", "ולכאן", "למה", "לי", "בשמיטין", "סגיא", "הא", "ודאי", "דלא", "כרבי", "יהודה"]

abbrev yearsFor (yehudah : Bool) (blocks : Nat) := if yehudah then 49*blocks else 50*blocks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["שנת", "חמשים", "אינה", "מן", "המנין"]) ∧
    (yearsFor false n = 49*n+n) := by
  refine ⟨by decide, ?_⟩
  simp [yearsFor]; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 5 = ["שנת", "חמשים", "עולה", "לכאן", "ולכאן"] ∧
     (words.drop 19).take 2 = ["בשמיטין", "סגיא"]) ∧
    (yearsFor false n ≠ yearsFor true n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [yearsFor]; omega

end Talmud.TheOverlapOfJubileeAndSabbaticalCounting
