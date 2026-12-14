import VerifiedTalmud.Catalog
/-! 91a:9. Take eighty and forty as the two totals. The first figure is abbreviated by a numeral letter in the text. Assume the same number for each of the two sinews. -/
namespace Talmud.TwoSinewsLashes
open Catalog

def words : List String := ["ת\"ש", "אכל", "ב'", "גידין", "מב'", "ירכות", "מב'", "בהמות", "סופג", "פ'", "רבי", "יהודה", "אומר", "אינו", "סופג", "אלא", "ארבעים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 1 = ["יהודה"]) else
  false

theorem textualCase (f y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["רבי", "יהודה", "אומר", "אינו", "סופג", "אלא", "ארבעים"]) ∧
    (f = 80 → y = 40 → f = 2*y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 2 = ["בהמות", "סופג"]) ∧
    (a = 40 → b = 40 → a + b = 80) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoSinewsLashes
