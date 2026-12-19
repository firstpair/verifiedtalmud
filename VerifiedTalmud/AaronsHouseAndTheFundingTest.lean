import VerifiedTalmud.Catalog
/-! 14a:3–7. The people’s goat has a separate source for public funding. For Aaron’s bull, distinguish a mere instruction from the repeated phrase taken as a condition of validity. The other priests contribute to neither offering. In the proposed contrast only their inclusion in the household explains coverage by the bull together with exclusion from the people’s goat. -/
namespace Talmud.AaronsHouseAndTheFundingTest
open Catalog

def paragraph3 : List String := ["ומאי", "אם", "נפשך", "לומר", "וכ\"ת", "ביתו", "כתיב", "כולן", "קרויין", "ביתו", "שנא'", "בית", "אהרן", "ברכו", "את", "ה'", "יראי", "ה'", "ברכו", "את", "ה'"]
def paragraph4 : List String := ["והאי", "אשר", "לעם", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "דקאמר", "רחמנא", "מדעם", "ליהוי", "ההוא", "(ויקרא", "טז,", "ה)", "מומאת", "עדת", "בני", "ישראל", "נפקא"]
def paragraph5 : List String := ["והאי", "אשר", "לו", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא", "משלו", "הוא", "מביא", "ואינו", "מביא", "משל", "צבור"]
def paragraph6 : List String := ["יכול", "לא", "יביא", "משל", "צבור", "שאין", "הצבור", "מתכפרין", "בו", "אבל", "יביא", "משל", "אחיו", "הכהנים", "שאחיו", "הכהנים", "מתכפרין", "בו", "ת\"ל", "(ויקרא", "טז,", "ו)", "אשר", "לו", "יכול", "לא", "יביא", "ואם", "הביא", "כשר", "ת\"ל", "שוב", "אשר", "לו", "הכתוב", "שנה", "עליו", "לעכב"]
def paragraph7 : List String := ["תנא", "הכי", "קא", "קשיא", "ליה", "מאי", "שנא", "בדעם", "דלא", "מכפר", "דלא", "קא", "חסרי", "ביה", "ממונא", "דכתיב", "אשר", "לעם", "בדאהרן", "נמי", "לא", "קא", "חסרי", "ביה", "ממונא", "וקאמר", "כולן", "קרויין", "ביתו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
inductive Payer where
  | highPriest | publicFunds | colleagues
  deriving DecidableEq
def validBull (strict : Bool) (p : Payer) := !strict || p == .highPriest
def coversColleagues (contributed bull countedAsHouse : Bool) :=
  contributed || (bull && countedAsHouse)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 11).take 2 = ["בית", "אהרן"]) else
  false

theorem textualCase (p : Payer) :
    (inPassage «aaron» = true ∧
     (words.drop 22).take 2 = ["אשר", "לעם"] ∧
     (words.drop 39).take 4 = ["עדת", "בני", "ישראל", "נפקא"] ∧
     (words.drop 53).take 7 = ["משלו", "הוא", "מביא", "ואינו", "מביא", "משל", "צבור"] ∧
     (words.drop 71).take 3 = ["משל", "אחיו", "הכהנים"] ∧
     (words.drop 92).take 6 = ["אשר", "לו", "הכתוב", "שנה", "עליו", "לעכב"]) ∧
    ((validBull true p = true ↔ p = .highPriest) ∧ (validBull false p ≠ validBull true p ↔ p = .publicFunds ∨ p = .colleagues)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (family : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 7).take 3 = ["כולן", "קרויין", "ביתו"] ∧
     (words.drop 11).take 2 = ["בית", "אהרן"] ∧
     (words.drop 116).take 7 = ["בדאהרן", "נמי", "לא", "קא", "חסרי", "ביה", "ממונא"] ∧
     (words.drop 123).take 4 = ["וקאמר", "כולן", "קרויין", "ביתו"]) ∧
    ((coversColleagues false true family = true ∧ coversColleagues false false family = false) ↔ family = true) := by
  refine ⟨by decide, ?_⟩
  cases family <;> decide

end Talmud.AaronsHouseAndTheFundingTest
