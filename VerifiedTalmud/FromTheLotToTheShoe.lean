import VerifiedTalmud.Catalog
/-! 14a:10–19. The proposed analogy would add a divorce document to release by ḥalitza. In the Yom Kippur comparison, a fixed rite alone still leaves the inference to verbal designation open. With the fixed rite assumed, measure the effect of adding a specific exclusion. The two instances of “for her” have other readings. The answer uses the extra wording for the shoe both to exclude alternatives and allow someone else’s shoe. For the three defects in this list test walkability, majority coverage and the heel independently of ownership. -/
namespace Talmud.FromTheLotToTheShoe
open Catalog

def paragraph10 : List String := ["ותהא", "יבמה", "יוצאת", "בגט", "מקל", "וחומר", "ומה", "אשת", "איש", "שאין", "יוצאה", "בחליצה", "יוצאה", "בגט", "זו", "שיוצאה", "בחליצה", "אין", "דין", "שיוצאה", "בגט", "אמר", "קרא", "(דברים", "כה,", "ט)", "ככה", "וככה", "עיכובא"]
def paragraph11 : List String := ["וכל", "היכא", "דאיכא", "עיכובא", "לא", "דרשי", "ק\"ו", "והא", "יוה\"כ", "דכתיב", "(ויקרא", "טז,", "ח)", "גורל", "וחוקה"]
def paragraph12 : List String := ["ותניא", "(ויקרא", "טז,", "ט)", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]
def paragraph13 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "במקום", "שלא", "קידש", "הגורל", "קידש", "השם", "מקום", "שקידש", "הגורל", "אינו", "דין", "שיקדש", "השם"]
def paragraph14 : List String := ["ת\"ל", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת", "וטעמא", "דמעטיה", "קרא", "הא", "לאו", "הכי", "דרשינן", "קל", "וחומר", "אע\"ג", "דכתיב", "ביה", "חוקה"]
def paragraph15 : List String := ["אמר", "קרא", "(דברים", "כד,", "א)", "לה", "לה", "ולא", "ליבמה", "ואימא", "לה", "לשמה"]
def paragraph16 : List String := ["תרי", "לה", "כתיבי", "ואכתי", "מיבעי", "ליה", "חד", "לה", "לשמה", "ואידך", "לה", "ולא", "לה", "ולחבירתה"]
def paragraph17 : List String := ["אלא", "אמר", "קרא", "(דברים", "כה,", "ט)", "נעל", "נעל", "אין", "מידי", "אחרינא", "לא"]
def paragraph18 : List String := ["והאי", "נעל", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא", "נעלו", "אין", "לי", "אלא", "נעלו", "נעל", "של", "כל", "אדם", "מנא", "ליה"]
def paragraph19 : List String := ["ת\"ל", "נעל", "נעל", "ריבה", "א\"כ", "מה", "ת\"ל", "נעלו", "נעלו", "הראוי", "לו", "פרט", "לגדול", "שאין", "יכול", "להלך", "בו", "פרט", "לקטן", "שאין", "חופה", "את", "רוב", "רגלו", "פרט"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context14bp1 : List String := ["למסולים", "שאין", "לו", "עקב", "אם", "כן", "ניכתוב", "קרא", "נעל", "מאי", "הנעל", "שמעת", "מינה", "תרתי:"]
def inferAlternative (analogy fixedRite expressLimit : Bool) :=
  analogy && !(fixedRite && expressLimit)
def shoe (walking majority heel : Bool) (_owns : Bool) := walking && majority && heel

theorem textualCase (a : Bool) :
    ((words.drop 0).take 6 = ["ותהא", "יבמה", "יוצאת", "בגט", "מקל", "וחומר"] ∧
     (words.drop 26).take 3 = ["ככה", "וככה", "עיכובא"] ∧
     (words.drop 42).take 2 = ["גורל", "וחוקה"] ∧
     (words.drop 50).take 7 = ["הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"] ∧
     (words.drop 68).take 7 = ["מקום", "שקידש", "הגורל", "אינו", "דין", "שיקדש", "השם"] ∧
     (words.drop 88).take 6 = ["הא", "לאו", "הכי", "דרשינן", "קל", "וחומר"]) ∧
    (inferAlternative a true false ≠ inferAlternative a true true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w m h own : Bool) :
    ((words.drop 104).take 3 = ["לה", "ולא", "ליבמה"] ∧
     (words.drop 110).take 3 = ["תרי", "לה", "כתיבי"] ∧
     (words.drop 116).take 3 = ["חד", "לה", "לשמה"] ∧
     (words.drop 121).take 3 = ["ולא", "לה", "ולחבירתה"] ∧
     (words.drop 131).take 5 = ["נעל", "אין", "מידי", "אחרינא", "לא"] ∧
     (words.drop 150).take 4 = ["נעל", "של", "כל", "אדם"] ∧
     (words.drop 164).take 3 = ["נעלו", "הראוי", "לו"] ∧
     (words.drop 167).take 6 = ["פרט", "לגדול", "שאין", "יכול", "להלך", "בו"] ∧
     (words.drop 175).take 5 = ["שאין", "חופה", "את", "רוב", "רגלו"]) ∧
    (((context14bp1.drop 0).take 4 = ["למסולים", "שאין", "לו", "עקב"] ∧ (context14bp1.drop 8).take 6 = ["נעל", "מאי", "הנעל", "שמעת", "מינה", "תרתי:"]) ∧ (shoe w m h own = shoe w m h (!own) ∧ (shoe w m h own = true ↔ w = true ∧ m = true ∧ h = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> cases h <;> cases own <;> decide

end Talmud.FromTheLotToTheShoe
