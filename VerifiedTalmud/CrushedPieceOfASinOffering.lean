import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:6–7. The flags mark a piece that was crushed and Rabbi Yehuda’s view. He sets it in a crushed piece, which mixes in and is nullified on the first tanna’s view. The text titles him רבי; the catalog entry is רב חייא בריה דרב הונא, taken as the same Amora. If the piece was crushed, why does Rabbi Yehuda say it is not nullified? On his view the model gives no nullification even for a crushed piece. -/
namespace Talmud.CrushedPieceOfASinOffering
open Catalog

def paragraph6 : List String := ["קתני", "מיהת", "רישא", "תעלה", "אמר", "רבי", "חייא", "בריה", "דרב", "הונא", "בנימוחה"]
def paragraph7 : List String := ["אי", "הכי", "מאי", "טעמא", "דר'", "יהודה"]

def words : List String := paragraph6 ++ paragraph7
abbrev nullified (crushed rYehudasView : Bool) : Bool := crushed && !rYehudasView

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-huna» then decide ((words.drop 5).take 5 = ["רבי", "חייא", "בריה", "דרב", "הונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 1 = ["בנימוחה"]) ∧
    (nullified true false = true ∧ nullified false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["אי", "הכי", "מאי", "טעמא", "דר'", "יהודה"]) ∧
    (nullified c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CrushedPieceOfASinOffering
