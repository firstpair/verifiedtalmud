import VerifiedTalmud.Catalog
/-! 10a:5–6. Rav Ashi says the mishna follows Rabbi Yehuda, who forbids a woman raped by one’s father. The first flag marks Rabbi Yehuda’s view, the second a woman raped by the father, the third his wife. Rav Ashi holds that Rabbi (Yehuda HaNasi) does not accept these general rules and that the mishna deals with disputed halakhot: the views give different answers for the woman raped by the father. -/
namespace Talmud.RapedByHisFatherInTheMishna
open Catalog

def paragraph5 : List String := ["רב", "אשי", "אמר", "לעולם", "לית", "ליה", "לרבי", "הני", "כללי", "ובפלוגתא", "קמיירי", "ומאי", "כמדומה", "אני", "שאין", "לו", "מוח", "בקדקדו", "דקאמר", "ליה"]
def paragraph6 : List String := ["ה\"ק", "ליה", "מ\"ט", "לא", "דייקת", "מתני'", "דמתני'", "ר'", "יהודה", "היא", "[דאסר", "באנוסת", "אביו]"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidden (yehuda raped married : Bool) : Bool := married || (yehuda && raped)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["לרבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 3 = ["ר'", "יהודה", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 4 = ["מ\"ט", "לא", "דייקת", "מתני'"]) ∧
    (forbidden true true false = true ∧ forbidden false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 2 = ["ובפלוגתא", "קמיירי"]) ∧
    (forbidden true true false ≠ forbidden false true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RapedByHisFatherInTheMishna
