import VerifiedTalmud.Catalog
/-! 55b:11–18. The cited verbs separate sending forth from consuming. Among the five candidates model the four expressly compared cases. For a pit the cover is the concrete example of sufficient guarding. Rabba appeals to the specific wording. If sheep directs attention only to Eating and Trampling, both Rabbi Meir and Rabbi Yehuda remain possible. In the rival comparison include the forewarned Horn case where their guards differ. -/
namespace Talmud.FourKindsOfReducedGuarding
open Catalog

def paragraph11 : List String := ["בור", "דכתיב", "(שמות", "כא,", "לג)", "כי", "יפתח", "איש", "בור", "או", "כי", "יכרה", "איש", "בור", "ולא", "יכסנו", "הא", "כסהו", "פטור"]
def paragraph12 : List String := ["אש", "דכתיב", "(שמות", "כב,", "ה)", "שלם", "ישלם", "המבעיר", "את", "הבערה", "עד", "דעביד", "כעין", "מבעיר"]
def paragraph13 : List String := ["שן", "דכתיב", "(שמות", "כב,", "ד)", "ובער", "בשדה", "אחר", "עד", "דעביד", "כעין", "ובער"]
def paragraph14 : List String := ["רגל", "דכתיב", "ושלח", "עד", "דעביד", "כעין", "ושלח"]
def paragraph15 : List String := ["ותניא", "ושלח", "זה", "הרגל", "וכן", "הוא", "אומר", "(ישעיהו", "לב,", "כ)", "משלחי", "רגל", "השור", "והחמור", "ובער", "זה", "השן", "וכן", "הוא", "אומר", "(מלכים", "א", "יד,", "י)", "כאשר", "יבער", "הגלל", "עד", "תומו"]
def paragraph16 : List String := ["טעמא", "דעביד", "כעין", "ושלח", "ובער", "הא", "לא", "עביד", "לא"]
def paragraph17 : List String := ["אמר", "רבה", "מתניתין", "נמי", "דיקא", "דקתני", "צאן", "מכדי", "בשור", "קא", "עסקינן", "ואתי", "ניתני", "שור", "מאי", "שנא", "דקתני", "צאן", "לאו", "משום", "דהתורה", "מיעטה", "בשמירתן"]
def paragraph18 : List String := ["לאו", "משום", "דכאן", "קרן", "לא", "כתיבא", "בה", "שן", "ורגל", "הוא", "דכתיב", "ביה", "וקמ\"ל", "דשן", "ורגל", "דמועדין", "הוא", "ש\"מ:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context55bp17 : List String := ["אמר", "רבה", "מתניתין", "נמי", "דיקא", "דקתני", "צאן", "מכדי", "בשור", "קא", "עסקינן", "ואתי", "ניתני", "שור", "מאי", "שנא", "דקתני", "צאן", "לאו", "משום", "דהתורה", "מיעטה", "בשמירתן"]
def context55bp10 : List String := ["אפילו", "תימא", "ר\"מ", "שאני", "שן", "ורגל", "דהתורה", "מיעטה", "בשמירתן", "דאמר", "ר'", "אלעזר", "ואמרי", "לה", "במתניתא", "תנא", "ארבעה", "דברים", "התורה", "מיעטה", "בשמירתן", "ואלו", "הן", "בור", "ואש", "שן", "ורגל"]
def context55bp9 : List String := ["ר'", "יהודה", "אומר", "תם", "חייב", "מועד", "פטור", "שנאמר", "(שמות", "כא,", "לו)", "ולא", "ישמרנו", "בעליו", "ושמור", "הוא", "זה", "ר\"א", "אומר", "אין", "לו", "שמירה", "אלא", "סכין"]
inductive Cause where
  | pit | fire | eating | trampling | horn
  deriving DecidableEq
def reduced (kind : Cause) := kind != .horn
def possible (meir hornIncluded : Bool) := !hornIncluded || !meir
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context55bp17.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-meir» then decide ((context55bp10.drop 2).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context55bp9.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (x : Cause) :
    ((words.drop 0).take 2 = ["בור", "דכתיב"] ∧
     (words.drop 16).take 3 = ["הא", "כסהו", "פטור"] ∧
     (words.drop 19).take 2 = ["אש", "דכתיב"] ∧
     (words.drop 29).take 4 = ["עד", "דעביד", "כעין", "מבעיר"] ∧
     (words.drop 33).take 2 = ["שן", "דכתיב"] ∧
     (words.drop 41).take 4 = ["עד", "דעביד", "כעין", "ובער"] ∧
     (words.drop 45).take 3 = ["רגל", "דכתיב", "ושלח"] ∧
     (words.drop 53).take 3 = ["ושלח", "זה", "הרגל"] ∧
     (words.drop 66).take 3 = ["ובער", "זה", "השן"] ∧
     (words.drop 81).take 9 = ["טעמא", "דעביד", "כעין", "ושלח", "ובער", "הא", "לא", "עביד", "לא"]) ∧
    (((context55bp10.drop 16).take 11 = ["ארבעה", "דברים", "התורה", "מיעטה", "בשמירתן", "ואלו", "הן", "בור", "ואש", "שן", "ורגל"]) ∧ ((reduced x = true ∧ x ≠ .pit ∧ x ≠ .fire) ↔ x = .eating ∨ x = .trampling)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (horn : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 90).take 7 = ["אמר", "רבה", "מתניתין", "נמי", "דיקא", "דקתני", "צאן"] ∧
     (words.drop 108).take 5 = ["לאו", "משום", "דהתורה", "מיעטה", "בשמירתן"] ∧
     (words.drop 116).take 9 = ["קרן", "לא", "כתיבא", "בה", "שן", "ורגל", "הוא", "דכתיב", "ביה"] ∧
     (words.drop 126).take 5 = ["דשן", "ורגל", "דמועדין", "הוא", "ש\"מ:"]) ∧
    (possible true horn ≠ possible false horn ↔ horn = true) := by
  refine ⟨by decide, ?_⟩
  cases horn <;> decide

end Talmud.FourKindsOfReducedGuarding
