import VerifiedTalmud.Catalog
/-! 74a:5, 74a:16. In Abaye’s account assume the first injury releases the slave. Compare the value attached to the second injury, leaving the computation of the witnesses’ penalty separate. In the exchange of Rav Aḥa son of Rav Ika with Rav Ashi, Rava places contradiction before a later refutation of the original witnesses’ whereabouts. Under that chronology the two stages must be compatible. -/
namespace Talmud.ReversingEyeAndTooth
open Catalog

def paragraph5 : List String := ["ודקא", "אפכינן", "ואזמינהו"]
def paragraph16 : List String := ["ואי", "סלקא", "דעתך", "הכחשה", "לאו", "תחילת", "הזמה", "היא", "אמאי", "משלמי", "הא", "אתכחשו", "להו", "מעיקרא", "אלא", "שמע", "מינה", "הכחשה", "תחילת", "הזמה", "היא"]
def context74ap17 : List String := ["ואביי", "אמר", "לך", "בשלמא", "רישא", "לא", "סגי", "דלא", "שלש", "כיתות", "שהרי", "קתני", "הרב", "אומר", "כן"]
def context74ap13 : List String := ["אמר", "ליה", "רבא", "סבר", "מדרישא", "בשלש", "כיתות", "סיפא", "נמי", "בשלש", "ודייק", "מסיפא"]
def context74ap10 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "איקא", "לרב", "אשי", "דוקיא", "דרבא", "מהיכא", "אילימא", "מרישא", "רישא", "מי", "קא", "מתכחשי", "מציעאי"]
def context74ap2 : List String := ["דקתני", "סיפא", "מעידנו", "את", "איש", "פלוני", "שהפיל", "את", "שן", "עבדו", "וסימא", "את", "עינו", "שהרי", "העבד", "אומר", "כן", "ונמצאו", "זוממין", "משלמין", "דמי", "עין", "לרב"]
def context74ap4 : List String := ["אלא", "פשיטא", "דקא", "מודו", "כולהו", "בחבלא"]
def context74ap15 : List String := ["ואתו", "בי", "תרי", "אחריני", "ואמרי", "סימא", "את", "עינו", "והפיל", "את", "שינו", "דקא", "מכחשי", "להו", "להני", "קמאי", "ונמצאו", "זוממין", "קמאי", "משלמין", "דמי", "עין", "לרב"]
def words : List String := paragraph5 ++ paragraph16

def secondValue (toothFirst : Bool) (tooth eye : Nat) := if toothFirst then eye else tooth
def canPenalize (contradiction countsAsStart laterRefutation : Bool) :=
  laterRefutation && (!contradiction || countsAsStart)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context74ap17.drop 0).take 3 = ["ואביי", "אמר", "לך"]) else
  if p = «rava» then decide ((context74ap13.drop 2).take 2 = ["רבא", "סבר"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((context74ap10.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-ashi» then decide ((context74ap10.drop 6).take 2 = ["לרב", "אשי"]) else
  false

theorem switch (tooth eye : Nat) :
    (inPassage «abaye» = true ∧
     (context74ap2.drop 6).take 7 = ["שהפיל", "את", "שן", "עבדו", "וסימא", "את", "עינו"] ∧
     (context74ap4.drop 2).take 4 = ["דקא", "מודו", "כולהו", "בחבלא"] ∧
     (words.drop 0).take 3 = ["ודקא", "אפכינן", "ואזמינהו"]) ∧
    (tooth < eye → secondValue false tooth eye < secondValue true tooth eye ∧ secondValue true tooth eye - secondValue false tooth eye = eye - tooth) := by
  refine ⟨by decide, ?_⟩
  simp [secondValue]

theorem threePairs (compatible later : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (context74ap15.drop 11).take 7 = ["דקא", "מכחשי", "להו", "להני", "קמאי", "ונמצאו", "זוממין"] ∧
     (words.drop 6).take 7 = ["הכחשה", "לאו", "תחילת", "הזמה", "היא", "אמאי", "משלמי"] ∧
     (words.drop 17).take 7 = ["אלא", "שמע", "מינה", "הכחשה", "תחילת", "הזמה", "היא"]) ∧
    ((canPenalize true compatible later = true ↔ compatible = true ∧ later = true) ∧ canPenalize true compatible false = false) := by
  refine ⟨by decide, ?_⟩
  cases compatible <;> cases later <;> decide

end Talmud.ReversingEyeAndTooth
