import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:9–10, 77a:11–12, 77a:13, 77a:16, 77a:17, 77a:18. Compare the proposed inference for the woman with the priest and child in this prohibited union. Both implications between transgression and disqualification have counterexamples. The child’s status from conception makes comparison vulnerable. Use previous fitness together with the resulting disqualification for the alternative reading. Rav Yehuda specifies priestly disqualification. Rabba distinguishes prior fitness and Rav Yitzḥak bar Avin discusses the explicit scriptural category. In the birth case alone a forbidden union without a priestly basis separates the two rules. Hold one woman and a single act fixed. However many earlier marriages supplied the same designation, none adds a fresh prohibition under the resolved reading. For one person, take each of the three new restrictions in the listed order as extending scope, following the later explanation. Reversing gives zero such additions. The widows of Reuven, Shimon and Levi could be three women, as in the objection, or one woman widowed three times, as in the resolution. Keep the kind of prohibition fixed throughout. -/
namespace Talmud.StatusAtBirthAndLater
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "לא", "יחלל", "זרעו", "אין", "לי", "אלא", "זרעו", "היא", "עצמה", "מנין", "אמרת", "קל", "וחומר", "מה", "זרעו", "שלא", "עבר", "עבירה", "מתחלל", "היא", "שעברה", "עבירה", "אינו", "דין", "שמתחללת"]
def paragraph10 : List String := ["הוא", "עצמו", "יוכיח", "שעבר", "עבירה", "ואין", "מתחלל", "מה", "להוא", "שכן", "אין", "מתחלל", "בכל", "מקום", "תאמר", "בהיא", "שמתחללת", "בכ\"מ"]
def paragraph11 : List String := ["ואם", "נפשך", "לומר", "אמר", "קרא", "לא", "יחלל", "זרעו", "לא", "יחולל", "זה", "שהיה", "כשר", "ונתחלל"]
def paragraph12 : List String := ["מאי", "אם", "נפשך", "לומר", "וכי", "תימא", "איכא", "למיפרך", "מה", "לזרעו", "שכן", "יצירתו", "בעבירה", "אמר", "קרא", "לא", "יחלל", "לא", "יחולל", "זה", "שהיה", "כשר", "ונתחלל"]
def paragraph13 : List String := ["תנו", "רבנן", "איזו", "היא", "חללה", "כל", "שנולדה", "מן", "הפסולים", "מאי", "פסולים", "אילימא", "פסולים", "לו", "הרי", "מחזיר", "גרושתו", "דפסולה", "לו", "ובניה", "כשרים", "דכתי'", "(דברים", "כד,", "ד)", "תועבה", "היא", "היא", "תועבה", "ואין", "בניה", "תועבים"]
def paragraph16 : List String := ["ת\"ר", "אלמנה", "אלמנה", "אלמנה", "אינו", "חייב", "אלא", "אחת", "גרושה", "גרושה", "גרושה", "אינו", "חייב", "אלא", "אחת"]
def paragraph17 : List String := ["(ויקרא", "כא,", "יד)", "אלמנה", "וגרושה", "וחללה", "זונה", "בזמן", "שהם", "כסדר", "חייב", "על", "כל", "אחת", "ואחת", "זינתה", "ונתחללה", "ונתגרשה", "ונתארמלה", "אינו", "חייב", "אלא", "אחת"]
def paragraph18 : List String := ["אמר", "מר", "אלמנה", "אלמנה", "אלמנה", "אינו", "חייב", "אלא", "אחת", "האי", "אלמנה", "היכי", "דמי", "אילימא", "שבא", "על", "אלמנת", "ראובן", "ועל", "אלמנת", "שמעון", "ועל", "אלמנת", "לוי", "אמאי", "אינו", "חייב", "אלא", "אחת"]
def context77ap14 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "איזו", "היא", "חללה", "כל", "שנולדה", "מן", "פסול", "כהונה", "נולדה", "אין", "לא", "נולדה", "לא", "הרי", "אלמנה", "וגרושה", "זונה", "דלא", "נולדה", "וקא", "הויא", "חללה"]
def context77ap15 : List String := ["אמר", "רבה", "ה\"ק", "איזו", "חללה", "מוזכרת", "שלא", "היה", "לה", "שעת", "הכושר", "כלל", "כל", "שנולדה", "מן", "פסול", "כהונה", "מאי", "מוזכרת", "אמר", "רב", "יצחק", "בר", "אבין", "ה\"ק", "איזו", "היא", "חללה", "שעיקרה", "מדברי", "תורה", "ואין", "צריכין", "לפרש", "מדברי", "סופרים", "כל", "שנולדה", "מן", "פסולי", "כהונה"]
def context77bp1 : List String := ["הרי", "גופין", "מוחלקים", "הרי", "שמות", "מוחלקים"]
def context77bp4 : List String := ["לא", "צריכא", "שבא", "על", "אלמנת", "ראובן", "שהיתה", "אלמנת", "שמעון", "שהיתה", "אלמנת", "לוי", "מהו", "דתימא", "הרי", "שמות", "מוחלקים", "קמ\"ל", "גופים", "מוחלקים", "בעינן", "וליכא"]
def context77bp6 : List String := ["אמר", "רבא", "האי", "תנא", "איסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "מוסיף", "אית", "ליה"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph17 ++ paragraph18

inductive Role where
  | priest | woman | offspring
  deriving DecidableEq
def transgressed (r : Role) := r != .offspring
def disqualified (r : Role) := r != .priest
def previouslyFit (r : Role) := r != .offspring
def atBirth (unionForbidden priestSpecific : Bool) := unionForbidden && priestSpecific
def charges (bodies added : Nat) := bodies + added

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context77ap14.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((context77ap15.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-yitzhak-b-avin» then decide ((context77ap15.drop 20).take 4 = ["רב", "יצחק", "בר", "אבין"]) else
  if p = «reuven-kiddushin-widow» then decide ((words.drop 168).take 2 = ["אלמנת", "ראובן"]) else
  if p = «shimon-kiddushin-widow» then decide ((words.drop 171).take 2 = ["אלמנת", "שמעון"]) else
  if p = «levi-kiddushin-widow» then decide ((words.drop 174).take 2 = ["אלמנת", "לוי"]) else
  false

theorem objection :
    ((words.drop 15).take 6 = ["מה", "זרעו", "שלא", "עבר", "עבירה", "מתחלל"] ∧
     (words.drop 27).take 7 = ["הוא", "עצמו", "יוכיח", "שעבר", "עבירה", "ואין", "מתחלל"]) ∧
    ((transgressed .priest = true ∧ disqualified .priest = false) ∧ (transgressed .offspring = false ∧ disqualified .offspring = true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem transition (r : Role) :
    ((words.drop 53).take 6 = ["לא", "יחולל", "זה", "שהיה", "כשר", "ונתחלל"] ∧
     (words.drop 67).take 5 = ["מה", "לזרעו", "שכן", "יצירתו", "בעבירה"]) ∧
    (previouslyFit r = true ∧ disqualified r = true ↔ r = .woman) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem birth (u s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yitzhak-b-avin» = true ∧
     (context77ap14.drop 10).take 3 = ["מן", "פסול", "כהונה"] ∧
     (context77ap15.drop 6).take 6 = ["שלא", "היה", "לה", "שעת", "הכושר", "כלל"] ∧
     (words.drop 96).take 7 = ["הרי", "מחזיר", "גרושתו", "דפסולה", "לו", "ובניה", "כשרים"] ∧
     (words.drop 109).take 5 = ["היא", "תועבה", "ואין", "בניה", "תועבים"]) ∧
    (atBirth u s ≠ u ↔ u = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

theorem repetition (n : Nat) :
    ((context77bp4.drop 18).take 4 = ["גופים", "מוחלקים", "בעינן", "וליכא"] ∧
     (words.drop 115).take 7 = ["אלמנה", "אלמנה", "אלמנה", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 122).take 7 = ["גרושה", "גרושה", "גרושה", "אינו", "חייב", "אלא", "אחת"]) ∧
    (charges 1 0 < charges 1 n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold charges
  omega

theorem sequence (n : Nat) :
    ((context77bp6.drop 10).take 4 = ["איסור", "מוסיף", "אית", "ליה"] ∧
     (words.drop 136).take 8 = ["בזמן", "שהם", "כסדר", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 144).take 8 = ["זינתה", "ונתחללה", "ונתגרשה", "ונתארמלה", "אינו", "חייב", "אלא", "אחת"]) ∧
    ((charges 1 n = 4 ↔ n = 3) ∧ (charges 1 n = 1 ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold charges
  omega

theorem widows :
    (inPassage «reuven-kiddushin-widow» = true ∧
     inPassage «shimon-kiddushin-widow» = true ∧
     inPassage «levi-kiddushin-widow» = true ∧
     (context77bp1.drop 0).take 3 = ["הרי", "גופין", "מוחלקים"] ∧
     (context77bp4.drop 18).take 4 = ["גופים", "מוחלקים", "בעינן", "וליכא"] ∧
     (words.drop 168).take 8 = ["אלמנת", "ראובן", "ועל", "אלמנת", "שמעון", "ועל", "אלמנת", "לוי"] ∧
     (words.drop 176).take 5 = ["אמאי", "אינו", "חייב", "אלא", "אחת"]) ∧
    (charges 3 0 = 3 ∧ charges 1 0 = 1 ∧ charges 3 0 ≠ charges 1 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatusAtBirthAndLater
