import VerifiedTalmud.Catalog
/-! 54b:13–15. The first version says “your cattle”, the second “your ox and your donkey and all your cattle”; ox and donkey were singled out to teach about other creatures. The flags are a closing generalization, a likeness to the detail, and being the detail itself. Rabbi Yosei is taken to be the Tanna Rabbi Yosei ben Ḥalafta, quoting Rabbi Yishmael ben Elisha. A generalization then a detail includes only the detail; when the verse generalizes again, everything like the detail is included, namely all living creatures. -/
namespace Talmud.GeneralizationDetailGeneralization
open Catalog

def paragraph13 : List String := ["וגבי", "שבת", "מנלן", "דתניא", "ר'", "יוסי", "אומר", "משום", "ר'", "ישמעאל", "בדברות", "הראשונות", "נאמר", "(שמות", "כ,", "ט)", "עבדך", "ואמתך", "ובהמתך", "ובדברות", "האחרונות", "נאמר", "(דברים", "ה,", "יג)", "ושורך", "וחמורך", "וכל", "בהמתך", "והלא", "שור", "וחמור", "בכלל", "כל", "בהמה", "היו", "ולמה", "יצאו", "לומר", "לך", "מה", "שור", "וחמור", "האמור", "כאן", "חיה", "ועוף", "כיוצא", "בהן", "אף", "כל", "חיה", "ועוף", "כיוצא", "בהן"]
def paragraph14 : List String := ["אימא", "בהמה", "דדברות", "הראשונות", "כלל", "שורך", "וחמורך", "דדברות", "האחרונות", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "שור", "וחמור", "אין", "מידי", "אחרינא", "לא"]
def paragraph15 : List String := ["אמרי", "וכל", "בהמתך", "דדברות", "האחרונות", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "בעלי", "חיים", "אף", "כל", "בעלי", "חיים"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev included (generalAgain likeDetail isDetail : Bool) := isDetail || (generalAgain && likeDetail)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (g l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 9 = ["והלא", "שור", "וחמור", "בכלל", "כל", "בהמה", "היו", "ולמה", "יצאו"]) ∧
    (included g l true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 67).take 5 = ["אין", "בכלל", "אלא", "מה", "שבפרט"]) ∧
    (included false l false = false ∧ included true l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GeneralizationDetailGeneralization
