import VerifiedTalmud.Catalog
import VerifiedTalmud.BowingAsThePattern
/-! 60b:7–8, 60b:9, 60b:10–12, 60b:13–15, 60b:16–17. In the derivation following Rabbi Yirmeya’s list, contrast the target of the act with an offering outside its place. The two proposed readings can be separated without assuming that their extensions are disjoint. Following Abaye’s treatment of blood application with libation, fix the inner-service feature shared by the cited rites. Use the established comparison to test their inclusion under either generalization. Hold the requisite warning and sanction texts available. Treat bowing separately from the inner services and compare with applying only the latter category. Compare the baraita with the ensuing proposal of Rava bar Rav Ḥanan, retaining the identification used in BowingAsThePattern. Assume acts outside customary worship. Exclude explicit bowing itself and the inner rites before testing the addition of other acts of honor. Test the rejected suggestion that an express warning might switch the sanction. Compare it to a fixed rule for the same subject before the phrase specifying the recipient is applied. -/
namespace Talmud.ServiceAsAnExampleAndAsAnException
open Catalog

def paragraph7 : List String := ["מנהני", "מילי"]
def paragraph8 : List String := ["דתנו", "רבנן", "אילו", "נאמר", "(שמות", "כב,", "יט)", "זובח", "יחרם", "הייתי", "אומר", "בזובח", "קדשים", "בחוץ", "הכתוב", "מדבר", "תלמוד", "לומר", "לאלהים", "בזובח", "לעבודת", "כוכבים", "הכתוב", "מדבר"]
def paragraph9 : List String := ["אין", "לי", "אלא", "בזובח", "מקטר", "ומנסך", "מניין", "ת\"ל", "(שמות", "כב,", "יט)", "בלתי", "לה'", "לבדו", "ריקן", "העבודות", "כולן", "לשם", "המיוחד"]
def paragraph10 : List String := ["לפי", "שיצאה", "זביחה", "לידון", "בעבודות", "פנים", "מניין", "לרבות", "השתחואה"]
def paragraph11 : List String := ["ת\"ל", "(דברים", "יז,", "ג)", "וילך", "ויעבוד", "אלהים", "אחרים", "וישתחו", "להם", "וסמיך", "ליה", "(דברים", "יז,", "ה)", "והוצאת", "את", "האיש", "ההוא", "וגו'"]
def paragraph12 : List String := ["עונש", "שמענו", "אזהרה", "מניין", "ת\"ל", "(שמות", "לד,", "יד)", "כי", "לא", "תשתחוה", "לאל", "אחר"]
def paragraph13 : List String := ["יכול", "שאני", "מרבה", "המגפף", "והמנשק", "והמנעיל", "ת\"ל", "זובח"]
def paragraph14 : List String := ["זביחה", "בכלל", "היתה", "ולמה", "יצאה", "להקיש", "אליה", "ולומר", "לך", "מה", "זביחה", "מיוחדת", "שהיא", "עבודת", "פנים", "וחייבין", "עליה", "מיתה", "אף", "כל", "שהיא", "עבודת", "פנים", "וחייבין", "עליה", "מיתה"]
def paragraph15 : List String := ["יצאה", "השתחואה", "לידון", "בעצמה", "יצאה", "זביחה", "לידון", "על", "הכלל", "כולו"]
def paragraph16 : List String := ["אמר", "מר", "הייתי", "אומר", "בזובח", "קדשים", "בחוץ", "הכתוב", "מדבר", "זובח", "קדשים", "בחוץ", "כרת", "הוא"]
def paragraph17 : List String := ["סלקא", "דעתך", "אמינא", "כי", "אתרו", "ביה", "קטלא", "כי", "לא", "אתרו", "ביה", "כרת", "קמ\"ל"]
def context60bp5 : List String := ["אמר", "רבי", "ירמיה", "הכי", "קאמר", "אחד", "העובד", "כדרכה", "ואחד", "המזבח", "ואחד", "המקטר", "ואחד", "המנסך", "ואחד", "המשתחוה", "ואפילו", "שלא", "כדרכה"]
def context60bp6 : List String := ["וליחשוב", "נמי", "זורק", "אמר", "אביי", "זורק", "היינו", "מנסך", "דכתיב", "(תהלים", "טז,", "ד)", "בל", "אסיך", "נסכיהם", "מדם"]
def context60bp18 : List String := ["אמר", "ליה", "רבא", "בר", "רב", "חנן", "לאביי", "אימא", "יצאה", "השתחואה", "ללמד", "על", "הכלל", "כולו"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

open BowingAsThePattern
def readings (foreignTarget offeringOutside : Bool) := (foreignTarget, offeringOutside)
def extendedRule (inner bows honor : Bool) := bows || liableToDeath inner honor false
def rival (inner bows honor : Bool) := bows || liableToDeath inner honor true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context60bp5.drop 0).take 3 = ["אמר", "רבי", "ירמיה"]) else
  if p = «abaye» then decide ((context60bp6.drop 3).take 2 = ["אמר", "אביי"]) else
  if p = «rabbah-b-rav-chanan» then decide ((context60bp18.drop 2).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  false

theorem target (f o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 2 = ["מנהני", "מילי"] ∧
     (words.drop 18).take 8 = ["תלמוד", "לומר", "לאלהים", "בזובח", "לעבודת", "כוכבים", "הכתוב", "מדבר"]) ∧
    ((readings f o).1 ≠ (readings f o).2 ↔ (f = true ∧ o = false) ∨ (f = false ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem serviceClass (b h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 30).take 3 = ["מקטר", "ומנסך", "מניין"] ∧
     (words.drop 40).take 5 = ["ריקן", "העבודות", "כולן", "לשם", "המיוחד"]) ∧
    (extendedRule true b h = true ∧ rival true b h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem specialCase (i b h : Bool) :
    ((words.drop 51).take 3 = ["מניין", "לרבות", "השתחואה"] ∧
     (words.drop 62).take 2 = ["וישתחו", "להם"] ∧
     (words.drop 74).take 4 = ["עונש", "שמענו", "אזהרה", "מניין"]) ∧
    (extendedRule i b h ≠ liableToDeath i h false ↔ i = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> cases h <;> decide

theorem exactDifference (i b h : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (context60bp18.drop 7).take 7 = ["אימא", "יצאה", "השתחואה", "ללמד", "על", "הכלל", "כולו"] ∧
     (words.drop 87).take 6 = ["יכול", "שאני", "מרבה", "המגפף", "והמנשק", "והמנעיל"] ∧
     (words.drop 104).take 6 = ["מה", "זביחה", "מיוחדת", "שהיא", "עבודת", "פנים"] ∧
     (words.drop 121).take 10 = ["יצאה", "השתחואה", "לידון", "בעצמה", "יצאה", "זביחה", "לידון", "על", "הכלל", "כולו"]) ∧
    (extendedRule i b h ≠ rival i b h ↔ i = false ∧ b = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> cases h <;> decide

theorem warningAlternative (notified fixed : Bool) :
    ((words.drop 140).take 5 = ["זובח", "קדשים", "בחוץ", "כרת", "הוא"] ∧
     (words.drop 148).take 9 = ["כי", "אתרו", "ביה", "קטלא", "כי", "לא", "אתרו", "ביה", "כרת"]) ∧
    ((if notified then false else fixed) ≠ fixed ↔ notified = true ∧ fixed = true) := by
  refine ⟨by decide, ?_⟩
  cases notified <;> cases fixed <;> decide

end Talmud.ServiceAsAnExampleAndAsAnException
