import VerifiedTalmud.Catalog
/-! 93b:18–20. The generations improved. The first flag marks that they still remember Rabbi Yehuda’s view and the second that they follow Rabbi Meir. While they remembered Rabbi Yehuda they were not trusted; once they forgot it they were. The first flag marks the view of the Sages and the second trust on the sinew. The Gemara reads the mishna so that the first tanna does not trust them about either and the Sages trust them about both. -/
namespace Talmud.ButchersTrustedOnceTheyForgot
open Catalog

def paragraph18 : List String := ["אכשור", "דרי", "מעיקרא", "סברוה", "כרבי", "יהודה", "הדר", "סברוה", "כרבי", "מאיר"]
def paragraph19 : List String := ["כמה", "דהוו", "דכירי", "לה", "לדרבי", "יהודה", "לא", "מהימני", "והשתא", "דאנשיוה", "לדרבי", "יהודה", "מהימני:"]
def paragraph20 : List String := ["ועל", "החלב:", "חלב", "מאן", "דכר", "שמיה", "הכי", "קאמר", "אין", "נאמנין", "עליו", "ועל", "החלב", "וחכמים", "אומרים", "נאמנין", "עליו", "ועל", "החלב:"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev trusted (rememberYehuda followMeir : Bool) := !rememberYehuda && followMeir
abbrev trustedOnFat (sagesView trustedOnSinew : Bool) := sagesView && trustedOnSinew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["כרבי", "יהודה", "הדר"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["כרבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 4 = ["והשתא", "דאנשיוה", "לדרבי", "יהודה"]) ∧
    (trusted true m = false ∧ trusted false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 4 = ["וחכמים", "אומרים", "נאמנין", "עליו"]) ∧
    (trustedOnFat true t = t ∧ trustedOnFat false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ButchersTrustedOnceTheyForgot
