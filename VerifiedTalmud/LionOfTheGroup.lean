import VerifiedTalmud.Catalog
/-! 111b:2. Record only the ruling given by full name. Shmuel’s ruling names its tanna by abbreviation. Rava and Rabbi Ḥiyya bar Avin explain the earlier statement and do not rule like Rabbi Yehuda. -/
namespace Talmud.LionOfTheGroup
open Catalog

def words : List String := ["והאמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "הלכה", "כר'", "יהודה", "ורב", "חנן", "בר", "אמי", "אמר", "שמואל", "הלכה", "כר\"ש", "ורב", "חייא", "בר", "אבין", "מתני", "לה", "בלא", "גברי", "רב", "אמר", "הלכה", "כר'", "יהודה", "ושמואל", "אמר", "הלכה", "כר\"ש", "אלא", "אמר", "רבא", "אני", "וארי", "שבחבורה", "תרגימנא", "ומנו", "רבי", "חייא", "בר", "אבין", "הלכה", "כר\"ש", "ולאו", "מטעמיה"]

abbrev rulesLike (p : Person) : Option Person := if p = «rav» then some «rabbi-yehudah-b-ilai» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אשי", "אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 1 = ["שמואל"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 19).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["רב", "אמר", "הלכה", "כר'", "יהודה"]) ∧
    (rulesLike «rav» = some «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 9 = ["אני", "וארי", "שבחבורה", "תרגימנא", "ומנו", "רבי", "חייא", "בר", "אבין"]) ∧
    (rulesLike «rava» = none ∧ rulesLike «rav-hiyya-b-avin» = none ∧ rulesLike «shmuel-(amora)» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LionOfTheGroup
