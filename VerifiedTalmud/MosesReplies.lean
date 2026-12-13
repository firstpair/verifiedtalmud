import VerifiedTalmud.Catalog
/-! 88b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MosesReplies
open Catalog

def words : List String := ["אמר", "לו", "הקב\"ה", "למשה", "החזיר", "להן", "תשובה", "אמר", "לפניו", "רבש\"ע", "מתיירא", "אני", "שמא", "ישרפוני", "בהבל", "שבפיהם", "אמר", "לו", "אחוז", "בכסא", "כבודי", "וחזור", "להן", "תשובה", "שנאמר", "(איוב", "כו,", "ט)", "מאחז", "פני", "כסא", "פרשז", "עליו", "עננו", "ואמר", "ר'", "נחום", "מלמד", "שפירש", "שדי", "מזיו", "שכינתו", "ועננו", "עליו", "אמר", "לפניו", "רבונו", "של", "עולם", "תורה", "שאתה", "נותן", "לי", "מה", "כתיב", "בה", "(שמות", "כ,", "ב)", "אנכי", "ה'", "אלהיך", "אשר", "הוצאתיך", "מארץ", "מצרים", "אמר", "להן", "למצרים", "ירדתם", "לפרעה", "השתעבדתם", "תורה", "למה", "תהא", "לכם", "שוב", "מה", "כתיב", "בה", "לא", "יהיה", "לך", "אלהים", "אחרים", "בין", "עמים", "אתם", "שרויין", "שעובדין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «moses» then atWords ["למשה"] else
  if p = «rebbi-nahum» then atWords ["ר'", "נחום"] else
  if p = «pharaoh» then atWords ["לפרעה"] else
  []

theorem answer :
    witness «moses» = [3] ∧
    witness «rebbi-nahum» = [35] ∧
    atWords ["להן", "תשובה"] = [5, 22] ∧
    atWords ["אחוז", "בכסא", "כבודי"] = [18] ∧
    atWords ["שפירש", "שדי", "מזיו", "שכינתו"] = [38] := by decide

theorem egypt :
    witness «moses» = [3] ∧
    witness «pharaoh» = [70] ∧
    atWords ["אשר", "הוצאתיך", "מארץ", "מצרים"] = [62] ∧
    atWords ["למצרים", "ירדתם"] = [68] ∧
    atWords ["לפרעה", "השתעבדתם"] = [70] := by decide

end Talmud.MosesReplies
