import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreePiecesOfMaritalEvidence
/-! 90a:1, 90a:2, 90a:4, 90a:8–9, 90a:10–12, 90a:13–15. Read the three pieces of evidence together. A return on the original terms leaves one claim when the writing predates divorce. A later contract reverses that order and adds one. Equal dates are not considered. For the marriage continued upon majority or conversion, Rav Huna preserves the basic amount. Rav Yehuda’s initial reading includes the addition. The disputed sum is independent of the basic amount. Without a new designation the baraita gives only the usual two hundred or one hundred. With a positive original addition this excludes the broader reading in both cases. In the first example treat the earlier contract as senior. In the later example the surviving second wife’s contract precedes the first wife’s heirs. For claims of equal face value c, the junior receives nothing if assets do not exceed c. Both readings can use the same ordinary ordering. Let an estate of size c face two claims of size c. A final seizure and a reversible seizure differ whenever c is positive. The alternate report draws the opposite inference from wording repeated for symmetry. A fully funded estate cannot distinguish the two accounts of collection by the junior, independently of which account one favors. -/
namespace Talmud.SuccessiveContractsAndPriority
open Catalog

def paragraph1 : List String := ["אם", "גט", "קודם", "לכתובה", "גובה", "שתי", "כתובות", "כתובה", "קודמת", "לגט", "אינה", "גובה", "אלא", "כתובה", "אחת", "שהמגרש", "את", "אשתו", "והחזירה", "על", "מנת", "כתובה", "הראשונה", "החזירה:"]
def paragraph2 : List String := ["מתני׳", "קטן", "שהשיאו", "אביו", "כתובתה", "קיימת", "שע\"מ", "כן", "קיימה", "גר", "שנתגיירה", "אשתו", "עמו", "כתובתה", "קיימת", "שעל", "מנת", "כן", "קיימה:"]
def paragraph4 : List String := ["מיתיבי", "חידשו", "נוטלת", "מה", "שחידשו", "חידשו", "אין", "לא", "חידשו", "לא"]
def paragraph8 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "שתי", "נשים", "ומת", "הראשונה", "קודמת", "לשניה", "ויורשי", "הראשונה", "קודמין", "ליורשי", "שניה"]
def paragraph9 : List String := ["נשא", "את", "הראשונה", "ומתה", "נשא", "שניה", "ומת", "הוא", "שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה:"]
def paragraph10 : List String := ["גמ׳", "מדקתני", "הראשונה", "קודמת", "לשניה", "ולא", "קתני", "הראשונה", "יש", "לה", "והשניה", "אין", "לה", "מכלל", "דאי", "קדמה", "שניה", "ותפסה", "לא", "מפקינן", "מינה"]
def paragraph11 : List String := ["שמע", "מינה", "בעל", "חוב", "מאוחר", "שקדם", "וגבה", "מה", "שגבה", "גבה"]
def paragraph12 : List String := ["לעולם", "אימא", "לך", "מה", "שגבה", "לא", "גבה", "ומאי", "קודמת", "לגמרי", "קתני", "כדתנן", "בן", "קודם", "לבת"]
def paragraph13 : List String := ["איכא", "דאמרי", "מדלא", "קתני", "אם", "קדמה", "שניה", "ותפסה", "אין", "מוציאין", "מידה", "מכלל", "דאי", "קדמה", "שניה", "ותפסה", "מפקינן", "מינה"]
def paragraph14 : List String := ["שמע", "מינה", "בעל", "חוב", "מאוחר", "שקדם", "וגבה", "מה", "שגבה", "לא", "גבה"]
def paragraph15 : List String := ["לעולם", "אימא", "לך", "מה", "שגבה", "גבה", "איידי", "דתנא", "שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה"]
def context89bp21 : List String := ["ת\"ר", "הוציאה", "גט", "וכתובה", "ומיתה"]
def context90ap3 : List String := ["גמ׳", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "מנה", "מאתים", "אבל", "תוספת", "אין", "לה", "ורב", "יהודה", "אמר", "אפי'", "תוספת", "יש", "לה"]
def context90ap5 : List String := ["אימא", "אף", "מה", "שחידשו", "והא", "לא", "תני", "הכי", "חידשו", "נוטלת", "מה", "שחידשו", "לא", "חידשו", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה", "תיובתא", "דרב", "יהודה"]
def context90bp1 : List String := ["תנא", "נמי", "הראשונה", "קודמת", "לשניה:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def amount (retain : Bool) (base extra : Nat) := base + if retain then extra else 0
def juniorShare (assets senior junior : Nat) := min junior (assets - senior)
def kept (finalSeizure : Bool) (assets senior junior : Nat) :=
  if finalSeizure then min assets junior else juniorShare assets senior junior

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context90ap3.drop 1).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context90ap3.drop 13).take 2 = ["ורב", "יהודה"]) else
  false

theorem documents (k g : Nat) :
    ((context89bp21.drop 1).take 4 = ["הוציאה", "גט", "וכתובה", "ומיתה"] ∧
     (words.drop 0).take 7 = ["אם", "גט", "קודם", "לכתובה", "גובה", "שתי", "כתובות"] ∧
     (words.drop 19).take 5 = ["על", "מנת", "כתובה", "הראשונה", "החזירה:"]) ∧
    (k < g → ThreePiecesOfMaritalEvidence.claims k g = ThreePiecesOfMaritalEvidence.claims g k + 1) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [ThreePiecesOfMaritalEvidence.claims, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem continuation (b x : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 25).take 5 = ["קטן", "שהשיאו", "אביו", "כתובתה", "קיימת"] ∧
     (words.drop 33).take 6 = ["גר", "שנתגיירה", "אשתו", "עמו", "כתובתה", "קיימת"]) ∧
    (amount true b x - amount false b x = x) := by
  refine ⟨by decide, ?_⟩
  simp [amount]

theorem renewal (x : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context90ap5.drop 12).take 7 = ["לא", "חידשו", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה"] ∧
     (words.drop 44).take 9 = ["חידשו", "נוטלת", "מה", "שחידשו", "חידשו", "אין", "לא", "חידשו", "לא"]) ∧
    ((amount true 200 x = 200 ∨ amount true 100 x = 100) ↔ x = 0) := by
  refine ⟨by decide, ?_⟩
  simp [amount]

theorem firstInLine (a c : Nat) :
    ((words.drop 60).take 3 = ["הראשונה", "קודמת", "לשניה"] ∧
     (words.drop 76).take 5 = ["שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה:"]) ∧
    (juniorShare a c c = 0 ↔ a ≤ c ∨ c = 0) := by
  refine ⟨by decide, ?_⟩
  unfold juniorShare
  omega

theorem firstInference (c : Nat) :
    ((words.drop 94).take 8 = ["מכלל", "דאי", "קדמה", "שניה", "ותפסה", "לא", "מפקינן", "מינה"] ∧
     (words.drop 104).take 8 = ["בעל", "חוב", "מאוחר", "שקדם", "וגבה", "מה", "שגבה", "גבה"] ∧
     (words.drop 123).take 4 = ["כדתנן", "בן", "קודם", "לבת"]) ∧
    (0 < c → kept true c c c = c ∧ kept false c c c = 0 ∧ kept true c c c ≠ kept false c c c) := by
  refine ⟨by decide, ?_⟩
  simp [kept, juniorShare] <;> omega

theorem secondInference (a s j : Nat) :
    ((context90bp1.drop 0).take 5 = ["תנא", "נמי", "הראשונה", "קודמת", "לשניה:"] ∧
     (words.drop 138).take 7 = ["מכלל", "דאי", "קדמה", "שניה", "ותפסה", "מפקינן", "מינה"] ∧
     (words.drop 152).take 4 = ["מה", "שגבה", "לא", "גבה"] ∧
     (words.drop 162).take 7 = ["איידי", "דתנא", "שניה", "ויורשיה", "קודמין", "ליורשי", "הראשונה"]) ∧
    (s + j ≤ a → kept false a s j = kept true a s j) := by
  refine ⟨by decide, ?_⟩
  simp [kept, juniorShare] <;> omega

end Talmud.SuccessiveContractsAndPriority
