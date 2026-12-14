import VerifiedTalmud.Catalog
/-! 13b:11–12. The flags record conferring the title and granting permission to judge cases of fines. The flag records that Rabbi Yehuda ben Bava acted. This restates the counterfactual in the text. -/
namespace Talmud.OrdinationByTitle
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "בידא", "ממש", "סמכין", "ליה", "אמר", "ליה", "סמכין", "ליה", "בשמא", "קרי", "ליה", "רבי", "ויהבי", "ליה", "רשותא", "למידן", "דיני", "קנסות"]
def paragraph12 : List String := ["וחד", "לא", "סמיך", "והא", "אמר", "רב", "יהודה", "אמר", "רב", "ברם", "זכור", "אותו", "האיש", "לטוב", "ורבי", "יהודה", "בן", "בבא", "שמו", "שאילמלא", "הוא", "נשתכחו", "דיני", "קנסות", "מישראל", "נשתכחו", "נגרוסינהו", "אלא"]

def words : List String := paragraph11 ++ paragraph12
abbrev ordained (title permission : Bool) := title && permission
abbrev finesSurvive (acted : Bool) := acted

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 3).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 3 = ["רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["אמר", "רב", "ברם"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 41).take 3 = ["יהודה", "בן", "בבא"]) else
  false

theorem textualCase (t p : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 17).take 9 = ["קרי", "ליה", "רבי", "ויהבי", "ליה", "רשותא", "למידן", "דיני", "קנסות"]) ∧
    (ordained t p = true ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 45).take 6 = ["שאילמלא", "הוא", "נשתכחו", "דיני", "קנסות", "מישראל"]) ∧
    (finesSurvive b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OrdinationByTitle
