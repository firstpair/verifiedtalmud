import VerifiedTalmud.Catalog
/-! 49a:15–16. The flags record that the sellers told him to take his money and that he took it. Once told, they are not even unpaid bailees, though they must still accept the curse on one who does not stand by his word. The flags record such an offer and a man who keeps his word. Ravina, who tells the story, is not linked because two sages bear the name; the sage is Rav Tavut or Rav Shmuel bar Zutra. -/
namespace Talmud.SesameAndTheGivenWord
open Catalog

def paragraph15 : List String := ["ההוא", "גברא", "דיהיב", "זוזי", "אשומשמי", "לסוף", "אייקר", "שומשמי", "הדרו", "בהו", "ואמרו", "ליה", "לית", "לן", "שומשמי", "שקול", "זוזך", "לא", "שקיל", "זוזיה", "איגנוב", "אתו", "לקמיה", "דרבא", "אמר", "ליה", "כיון", "דאמרי", "לך", "שקול", "זוזך", "ולא", "שקלית", "לא", "מבעיא", "שומר", "שכר", "דלא", "הוי", "אלא", "אפילו", "שומר", "חנם", "נמי", "לא", "הוי", "אמרו", "ליה", "רבנן", "לרבא", "והא", "בעי", "לקבולי", "עליה", "מי", "שפרע", "אמר", "להו", "הכי", "נמי"]
def paragraph16 : List String := ["אמר", "רב", "פפי", "אמר", "לי", "רבינא", "לדידי", "אמר", "לי", "ההוא", "מרבנן", "ורב", "טבות", "שמיה", "ואמרי", "לה", "רב", "שמואל", "בר", "זוטרא", "שמיה", "דאי", "הוו", "יהבי", "ליה", "כל", "חללא", "דעלמא", "לא", "הוי", "קא", "משני", "בדבוריה", "בדידי", "הוה", "עובדא", "ההוא", "יומא", "אפניא", "דמעלי", "שבתא", "הוה", "והוה", "יתיבנא", "ואתא", "ההוא", "גברא", "וקאי", "אבבא", "אמר", "לי", "אית", "לך", "שומשמי", "לזבוני"]

def words : List String := paragraph15 ++ paragraph16
abbrev guardsMoney (toldTakeYourMoney buyerTook : Bool) := !toldTakeYourMoney && !buyerTook
abbrev changesWord (offeredTheWorld keepsHisWord : Bool) := offeredTheWorld && !keepsHisWord

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["לקמיה", "דרבא"]) else
  if p = «rav-pappi» then decide ((words.drop 61).take 2 = ["רב", "פפי"]) else
  if p = «rav-tavut» then decide ((words.drop 71).take 2 = ["ורב", "טבות"]) else
  if p = «rav-shmuel-b-zutra» then decide ((words.drop 77).take 3 = ["שמואל", "בר", "זוטרא"]) else
  false

theorem textualCase (t k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-tavut» = true ∧
     inPassage «rav-shmuel-b-zutra» = true ∧
     (words.drop 26).take 7 = ["כיון", "דאמרי", "לך", "שקול", "זוזך", "ולא", "שקלית"]) ∧
    (guardsMoney t k = true ↔ t = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-tavut» = true ∧
     inPassage «rav-shmuel-b-zutra» = true ∧
     (words.drop 88).take 5 = ["לא", "הוי", "קא", "משני", "בדבוריה"]) ∧
    (changesWord o true = false ∧ (changesWord o false = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SesameAndTheGivenWord
