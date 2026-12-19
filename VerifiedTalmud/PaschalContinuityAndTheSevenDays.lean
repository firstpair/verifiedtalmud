import VerifiedTalmud.Catalog
/-! 96a:19–25. Keep personal circumcision and estrangement separate. Mark the two explicit contrasts with teruma. Bone breaking is restricted here for a valid offering. The phrase about raw meat is also assigned to Rabba’s report from Rabbi Yitzḥak. Rabbi Yosei HaGelili gives a whole day for leaven in Egypt. Count leaven in days and the meal in nights. Only the former rises to seven, while haste belongs to Egypt. -/
namespace Talmud.PaschalContinuityAndTheSevenDays
open Catalog

def paragraph19 : List String := ["ואיצטריך", "למיכתב", "ערל", "ואיצטריך", "למכתב", "בן", "נכר", "דאי", "כתב", "רחמנא", "ערל", "משום", "דמאיס", "אבל", "בן", "נכר", "לא", "מאיס", "אימא", "לא", "צריכא", "ואי", "אשמעינן", "בן", "נכר", "משום", "דאין", "לבו", "לשמים", "אבל", "ערל", "דלבו", "לשמים", "אימא", "לא", "צריכא"]
def paragraph20 : List String := ["אלא", "מעתה", "(שמות", "יב,", "מה)", "תושב", "ושכיר", "לא", "יאכל", "בו", "הכי", "נמי", "דבו", "הוא", "אינו", "אוכל", "אבל", "אוכל", "הוא", "בפסח", "דורות", "אמר", "קרא", "ועבדת", "אלא", "בו", "למה", "לי", "בו", "המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "בתרומה"]
def paragraph21 : List String := ["אלא", "מעתה", "(שמות", "יב,", "מד)", "ומלתה", "אותו", "אז", "יאכל", "בו", "ה\"נ", "דבו", "אינו", "אוכל", "אבל", "אוכל", "בפסח", "דורות", "אמר", "קרא", "ועבדת", "אלא", "בו", "ל\"ל", "בו", "מילת", "זכריו", "ועבדיו", "מעכבת", "ואין", "מילת", "זכריו", "ועבדיו", "מעכבת", "בתרומה"]
def paragraph22 : List String := ["אלא", "מעתה", "דכתיב", "(במדבר", "ט,", "יב)", "ועצם", "לא", "ישברו", "בו", "ה\"נ", "דבו", "אינו", "שובר", "אבל", "שובר", "בפסח", "דורות", "אמר", "קרא", "ועבדת", "אלא", "בו", "למה", "לי", "בו", "בכשר", "ולא", "בפסול"]
def paragraph23 : List String := ["אלא", "מעתה", "דכתיב", "(שמות", "יב,", "ט)", "אל", "תאכלו", "ממנו", "נא", "ממנו", "אי", "אתה", "אוכל", "אבל", "אתה", "אוכל", "נא", "בפסח", "דורות", "אמר", "קרא", "ועבדת", "אלא", "ממנו", "למה", "לי", "לכדרבה", "א\"ר", "יצחק:"]
def paragraph24 : List String := ["ונאכל", "בחפזון", "וכו':", "מנא", "לן", "דאמר", "קרא", "(שמות", "יב,", "יא)", "ואכלתם", "אותו", "בחפזון", "אותו", "נאכל", "בחפזון", "ואין", "אחר", "נאכל", "בחפזון:"]
def paragraph25 : List String := ["ופסח", "דורות", "נוהג", "כל", "שבעה", "וכו':", "אמאי", "קאי", "אי", "לימא", "אפסח", "פסח", "כל", "שבעה", "מי", "איכא"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
def context96ap23 : List String := ["אלא", "מעתה", "דכתיב", "(שמות", "יב,", "ט)", "אל", "תאכלו", "ממנו", "נא", "ממנו", "אי", "אתה", "אוכל", "אבל", "אתה", "אוכל", "נא", "בפסח", "דורות", "אמר", "קרא", "ועבדת", "אלא", "ממנו", "למה", "לי", "לכדרבה", "א\"ר", "יצחק:"]
def context96bp1 : List String := ["אלא", "אחמץ", "מכלל", "דפסח", "מצרים", "לילה", "אחד", "ותו", "לא", "והתניא", "רבי", "יוסי", "הגלילי", "אומר", "מנין", "לפסח", "מצרים", "שאין", "חימוצו", "נוהג", "אלא", "יום", "אחד", "ת\"ל", "(שמות", "יג,", "ג)", "לא", "יאכל", "חמץ", "וסמיך", "ליה", "היום", "אתם", "יוצאים"]
def context96bp2 : List String := ["אלא", "ה\"ק", "לילה", "אחד", "והוא", "הדין", "לפסח", "דורות", "וחימוצו", "כל", "היום", "ופסח", "דורות", "נוהג", "כל", "שבעה:"]
inductive Barrier where
  | uncircumcised | estranged | dependents | bone | raw
  deriving DecidableEq
def restriction (b : Barrier) (later valid : Bool) : Bool :=
  match later with
  | true | false => b != .bone || valid
def uniqueToMeal (b : Barrier) := b == .estranged || b == .dependents
def duration (later leaven : Bool) : Nat := if leaven && later then 7 else 1
def haste (later : Bool) := !later
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context96ap23.drop 27).take 1 = ["לכדרבה"]) else
  if p = «rabbi-yitzhak» then decide ((context96ap23.drop 28).take 2 = ["א\"ר", "יצחק:"]) else
  if p = «rabbi-yose-hagelili» then decide ((context96bp1.drop 10).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (b : Barrier) (valid : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 7 = ["ואיצטריך", "למיכתב", "ערל", "ואיצטריך", "למכתב", "בן", "נכר"] ∧
     (words.drop 64).take 9 = ["בו", "המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "בתרומה"] ∧
     (words.drop 97).take 11 = ["בו", "מילת", "זכריו", "ועבדיו", "מעכבת", "ואין", "מילת", "זכריו", "ועבדיו", "מעכבת", "בתרומה"] ∧
     (words.drop 133).take 4 = ["בו", "בכשר", "ולא", "בפסול"] ∧
     (words.drop 143).take 4 = ["אל", "תאכלו", "ממנו", "נא"] ∧
     (words.drop 164).take 3 = ["לכדרבה", "א\"ר", "יצחק:"]) ∧
    (restriction b true valid = restriction b false valid ∧ (restriction b true valid = false ↔ b = .bone ∧ valid = false) ∧ (uniqueToMeal b = true ↔ b = .estranged ∨ b = .dependents)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases valid <;> decide

theorem consequence (later leaven : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 180).take 7 = ["אותו", "נאכל", "בחפזון", "ואין", "אחר", "נאכל", "בחפזון:"] ∧
     (words.drop 187).take 5 = ["ופסח", "דורות", "נוהג", "כל", "שבעה"] ∧
     (words.drop 198).take 5 = ["פסח", "כל", "שבעה", "מי", "איכא"]) ∧
    (((context96bp1.drop 17).take 6 = ["שאין", "חימוצו", "נוהג", "אלא", "יום", "אחד"] ∧ (context96bp2.drop 2).take 14 = ["לילה", "אחד", "והוא", "הדין", "לפסח", "דורות", "וחימוצו", "כל", "היום", "ופסח", "דורות", "נוהג", "כל", "שבעה:"]) ∧ ((duration later leaven = 7 ↔ haste later = false ∧ leaven = true) ∧ duration later false = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases later <;> cases leaven <;> decide

end Talmud.PaschalContinuityAndTheSevenDays
