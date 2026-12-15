import VerifiedTalmud.Catalog
/-! 3b:8. The Gemara: say we heard Rabbi Yehuda’s rule about the Great Sanhedrin. The flag marks the Great Sanhedrin. Verses are written about the Great Sanhedrin; did we hear him say it of other courts? The model links his rule to the courts with written verses. -/
namespace Talmud.RabbiYehudaOnlyForTheGreatSanhedrin
open Catalog

def words : List String := ["אימר", "דשמעת", "ליה", "לרבי", "יהודה", "בסנהדרי", "גדולה", "דכתיבי", "קראי", "בשאר", "בי", "דינא", "מי", "שמעת", "ליה"]

abbrev heardFor (p : Person) (greatSanhedrin : Bool) : Bool := decide (p = «rabbi-yehudah-b-ilai») && greatSanhedrin
abbrev versesWritten (greatSanhedrin : Bool) : Bool := greatSanhedrin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["אימר", "דשמעת", "ליה", "לרבי", "יהודה", "בסנהדרי", "גדולה"]) ∧
    (heardFor «rabbi-yehudah-b-ilai» g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 8 = ["דכתיבי", "קראי", "בשאר", "בי", "דינא", "מי", "שמעת", "ליה"]) ∧
    (heardFor «rabbi-yehudah-b-ilai» g = versesWritten g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RabbiYehudaOnlyForTheGreatSanhedrin
