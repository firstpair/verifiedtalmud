import VerifiedTalmud.Catalog
/-! 36a:22. An open exit prevents complete enclosure even with the top covered. The two configurations have the same assumed lack of intent. Only the physical openings vary. This tests enclosure alone. -/
namespace Talmud.YehudahAndTheHiveWindows
open Catalog

def words : List String := ["לעולם", "כולה", "רבי", "יהודה", "היא", "והכא", "במאי", "עסקינן", "דאית", "ביה", "כוי", "ולא", "תימא", "לרבי", "יהודה", "ובלבד", "שלא", "יתכוין", "לצוד"]

abbrev sealedHive (topCovered exitsOpen : Bool) := topCovered && !exitsOpen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 3 = ["דאית", "ביה", "כוי"]) ∧
    (sealedHive c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["ולא", "תימא", "לרבי", "יהודה", "ובלבד", "שלא", "יתכוין", "לצוד"]) ∧
    (sealedHive true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.YehudahAndTheHiveWindows
