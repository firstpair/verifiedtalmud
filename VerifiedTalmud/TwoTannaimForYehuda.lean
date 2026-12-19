import VerifiedTalmud.Catalog
/-! 54b:1. Two. Rabbi Yehuda. -/
namespace Talmud.TwoTannaimForYehuda
open Catalog

def words : List String := ["תרי", "תנאי", "נינהו", "ואליבא", "דר'", "יהודה"]

abbrev tannaim4517 : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["תרי", "תנאי", "נינהו"]) ∧
    (tannaim4517 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["ואליבא", "דר'", "יהודה"]) ∧
    (tannaim4517 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTannaimForYehuda
