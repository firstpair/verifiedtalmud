import VerifiedTalmud.Catalog
/-! 60a:16–17. Hillel the Elder’s words are joined to the verse, which Rava reads in both directions. Rabbi Yishmael son of Rabbi Yose answers the student that the verse speaks of words of Torah. -/
namespace Talmud.FearAndTrust
open Catalog

def paragraph16 : List String := ["ת\"ר", "מעשה", "בהלל", "הזקן", "שהיה", "בא", "בדרך", "ושמע", "קול", "צוחה", "בעיר", "אמר", "מובטח", "אני", "שאין", "זה", "בתוך", "ביתי", "ועליו", "הכתוב", "אומר", "(תהלים", "קיב,", "ז)", "משמועה", "רעה", "לא", "יירא", "נכון", "לבו", "בטוח", "בה'", "אמר", "רבא", "כל", "היכי", "דדרשת", "להאי", "קרא", "מרישיה", "לסיפיה", "מדריש", "מסיפיה", "לרישיה", "מדריש", "מרישיה", "לסיפיה", "מדריש", "משמועה", "רעה", "לא", "יירא", "מה", "טעם", "נכון", "לבו", "בטוח", "בה'", "מסיפיה", "לרישיה", "מדריש", "נכון", "לבו", "בטוח", "בה'", "משמועה", "רעה", "לא", "יירא"]
def paragraph17 : List String := ["ההוא", "תלמידא", "דהוה", "קא", "אזיל", "בתריה", "דרבי", "ישמעאל", "ברבי", "יוסי", "בשוקא", "דציון", "חזייה", "דקא", "מפחיד", "אמר", "ליה", "חטאה", "את", "דכתיב", "(ישעיהו", "לג,", "יד)", "פחדו", "בציון", "חטאים", "אמר", "ליה", "והכתיב", "(משלי", "כח,", "יד)", "אשרי", "אדם", "מפחד", "תמיד", "אמר", "ליה", "ההוא", "בדברי", "תורה", "כתיב"]

def words : List String := paragraph16 ++ paragraph17
abbrev fearsBadNews (trusting : Bool) := !trusting
abbrev praiseworthyFear (aboutTorah : Bool) := aboutTorah

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 2).take 2 = ["בהלל", "הזקן"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 76).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 12).take 6 = ["מובטח", "אני", "שאין", "זה", "בתוך", "ביתי"]) ∧
    (fearsBadNews t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 107).take 4 = ["ההוא", "בדברי", "תורה", "כתיב"]) ∧
    (praiseworthyFear a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FearAndTrust
