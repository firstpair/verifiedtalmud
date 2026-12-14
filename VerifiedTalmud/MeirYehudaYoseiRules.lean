import VerifiedTalmud.Catalog
/-! 46b:8. The tanna’im are Rabbi Meir, Rabbi Yehuda bar Ilai and Rabbi Yosei ben Ḥalafta. If Rabbi Meir yields to Rabbi Yehuda, who yields to Rabbi Yosei, he yields to Rabbi Yosei all the more. -/
namespace Talmud.MeirYehudaYoseiRules
open Catalog

def words : List String := ["כלשון", "הזה", "א\"ר", "יעקב", "בר", "אידי", "אמר", "ר'", "יוחנן", "ר'", "מאיר", "ור'", "יהודה", "הלכה", "כרבי", "יהודה", "רבי", "יהודה", "ורבי", "יוסי", "הלכה", "כרבי", "יוסי", "ואצ\"ל", "ר\"מ", "ור'", "יוסי", "הלכה", "כרבי", "יוסי", "השתא", "במקום", "רבי", "יהודה", "ליתא", "במקום", "רבי", "יוסי", "מיבעיא"]

abbrev prevails (a b : Person) : Person := if (a = «rabbi-meir» ∧ b = «rabbi-yehudah-b-ilai») ∨ (a = «rabbi-yehudah-b-ilai» ∧ b = «rabbi-meir») then «rabbi-yehudah-b-ilai» else if a = «rabbi-yose-b-chalafta» ∨ b = «rabbi-yose-b-chalafta» then «rabbi-yose-b-chalafta» else a

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 3).take 3 = ["יעקב", "בר", "אידי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 10 = ["הלכה", "כרבי", "יהודה", "רבי", "יהודה", "ורבי", "יוסי", "הלכה", "כרבי", "יוסי"]) ∧
    (prevails «rabbi-meir» «rabbi-yehudah-b-ilai» = «rabbi-yehudah-b-ilai» ∧ prevails «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 9 = ["השתא", "במקום", "רבי", "יהודה", "ליתא", "במקום", "רבי", "יוסי", "מיבעיא"]) ∧
    (prevails «rabbi-meir» «rabbi-yose-b-chalafta» = «rabbi-yose-b-chalafta» ∧ prevails (prevails «rabbi-meir» «rabbi-yehudah-b-ilai») «rabbi-yose-b-chalafta» = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirYehudaYoseiRules
