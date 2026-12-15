import VerifiedTalmud.Catalog
/-! 147a:7. The first flag says a spout is made of the garment, the second that it is Shabbat. In the name of Rabbi Elai, making a spout is forbidden on Shabbat. אסי בר היני is taken to be the catalog’s Isi bar Hini (איסי בר היני); Rabbi Elai is left unnamed because the spelling does not settle which one. The first flag says the fold forms the Babylonian pocket, the second that the garment is merely folded. Rabbi Zeira says the spout is the Babylonian pocket. -/
namespace Talmud.SpoutMadeOfAGarment
open Catalog

def words : List String := ["עולא", "איקלע", "לבי", "אסי", "בר", "היני", "בעו", "מיניה", "מהו", "לעשות", "מרזב", "בשבת", "אמר", "להו", "הכי", "אמר", "רבי", "אלעי", "אסור", "לעשות", "מרזב", "בשבת", "מאי", "מרזב", "אמר", "ר'", "זירא", "כיסי", "בבלייתא"]

abbrev forbidden (spout onShabbat : Bool) : Bool := spout && onShabbat
abbrev isSpout (babylonianPocket folded : Bool) : Bool := babylonianPocket || (folded && babylonianPocket)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["עולא", "איקלע"]) else
  if p = «isi-b-hini» then decide ((words.drop 3).take 3 = ["אסי", "בר", "היני"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «isi-b-hini» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 4 = ["אסור", "לעשות", "מרזב", "בשבת"]) ∧
    (forbidden true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «isi-b-hini» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 27).take 2 = ["כיסי", "בבלייתא"]) ∧
    (isSpout true f = true ∧ isSpout false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SpoutMadeOfAGarment
