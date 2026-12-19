import VerifiedTalmud.Catalog
/-! 37a:12–16. Model two explanations as multiplicities, the victim and descendants or multiple sites on trees and stones. Every count above one can be represented both ways. This tests compatibility, not a numerical claim about the verse. In the address to witnesses, a single ancestor underlies the world comparison for losing or sustaining one life and the rejection of ancestry claims. Model the imprint by a shared origin and a distinct imprint. The two objections to speaking continue on 37b. -/
namespace Talmud.BloodsAndTheSingleSeal
open Catalog

def paragraph12 : List String := ["שכן", "מצינו", "בקין", "שהרג", "את", "אחיו", "שנאמר", "(בראשית", "ד,", "י)", "דמי", "אחיך", "צועקים", "אינו", "אומר", "דם", "אחיך", "אלא", "דמי", "אחיך", "דמו", "ודם", "זרעותיו", "דבר", "אחר", "דמי", "אחיך", "שהיה", "דמו", "מושלך", "על", "העצים", "ועל", "האבנים"]
def paragraph13 : List String := ["לפיכך", "נברא", "אדם", "יחידי", "ללמדך", "שכל", "המאבד", "נפש", "אחת", "מישראל", "מעלה", "עליו", "הכתוב", "כאילו", "איבד", "עולם", "מלא", "וכל", "המקיים", "נפש", "אחת", "מישראל", "מעלה", "עליו", "הכתוב", "כאילו", "קיים", "עולם", "מלא"]
def paragraph14 : List String := ["ומפני", "שלום", "הבריות", "שלא", "יאמר", "אדם", "לחבירו", "אבא", "גדול", "מאביך", "ושלא", "יהו", "המינים", "אומרים", "הרבה", "רשויות", "בשמים"]
def paragraph15 : List String := ["ולהגיד", "גדולתו", "של", "הקב\"ה", "שאדם", "טובע", "כמה", "מטבעות", "בחותם", "אחד", "כולן", "דומין", "זה", "לזה", "ומלך", "מלכי", "המלכים", "הקב\"ה", "טבע", "כל", "אדם", "בחותמו", "של", "אדם", "הראשון", "ואין", "אחד", "מהן", "דומה", "לחבירו", "לפיכך", "כל", "אחד", "ואחד", "חייב", "לומר", "בשבילי", "נברא", "העולם"]
def paragraph16 : List String := ["ושמא", "תאמרו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context37ap12 : List String := ["שכן", "מצינו", "בקין", "שהרג", "את", "אחיו", "שנאמר", "(בראשית", "ד,", "י)", "דמי", "אחיך", "צועקים", "אינו", "אומר", "דם", "אחיך", "אלא", "דמי", "אחיך", "דמו", "ודם", "זרעותיו", "דבר", "אחר", "דמי", "אחיך", "שהיה", "דמו", "מושלך", "על", "העצים", "ועל", "האבנים"]
def context37ap13 : List String := ["לפיכך", "נברא", "אדם", "יחידי", "ללמדך", "שכל", "המאבד", "נפש", "אחת", "מישראל", "מעלה", "עליו", "הכתוב", "כאילו", "איבד", "עולם", "מלא", "וכל", "המקיים", "נפש", "אחת", "מישראל", "מעלה", "עליו", "הכתוב", "כאילו", "קיים", "עולם", "מלא"]
def context37bp1 : List String := ["מה", "לנו", "ולצרה", "הזאת", "והלא", "כבר", "נאמר", "(ויקרא", "ה,", "א)", "והוא", "עד", "או", "ראה", "או", "ידע", "אם", "לא", "יגיד", "וגו'", "ושמא", "תאמרו", "מה", "לנו", "לחוב", "בדמו", "של", "זה", "והלא", "כבר", "נאמר", "(משלי", "יא,", "י)", "באבוד", "רשעים", "רנה:"]
def descendantsReading (future : Nat) := 1 + future
def scatteredReading (trees stones : Nat) := trees + stones
def imprint (person : Nat) := (0, person)
def inPassage (p : Person) : Bool :=
  if p = «cain» then decide ((context37ap12.drop 2).take 1 = ["בקין"]) else
  if p = «adam» then decide ((context37ap13.drop 1).take 3 = ["נברא", "אדם", "יחידי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «cain» = true ∧
     (words.drop 2).take 4 = ["בקין", "שהרג", "את", "אחיו"] ∧
     (words.drop 13).take 7 = ["אינו", "אומר", "דם", "אחיך", "אלא", "דמי", "אחיך"] ∧
     (words.drop 20).take 3 = ["דמו", "ודם", "זרעותיו"] ∧
     (words.drop 29).take 5 = ["מושלך", "על", "העצים", "ועל", "האבנים"]) ∧
    (1 < n → descendantsReading (n-1) = n ∧ scatteredReading 1 (n-1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold descendantsReading scatteredReading
  omega

theorem consequence (a b : Nat) :
    (inPassage «adam» = true ∧
     (words.drop 34).take 4 = ["לפיכך", "נברא", "אדם", "יחידי"] ∧
     (words.drop 40).take 4 = ["המאבד", "נפש", "אחת", "מישראל"] ∧
     (words.drop 52).take 4 = ["המקיים", "נפש", "אחת", "מישראל"] ∧
     (words.drop 63).take 3 = ["ומפני", "שלום", "הבריות"] ∧
     (words.drop 101).take 4 = ["בחותמו", "של", "אדם", "הראשון"] ∧
     (words.drop 105).take 5 = ["ואין", "אחד", "מהן", "דומה", "לחבירו"] ∧
     (words.drop 119).take 2 = ["ושמא", "תאמרו"]) ∧
    (((context37bp1.drop 0).take 4 = ["מה", "לנו", "ולצרה", "הזאת"] ∧ (context37bp1.drop 10).take 9 = ["והוא", "עד", "או", "ראה", "או", "ידע", "אם", "לא", "יגיד"] ∧ (context37bp1.drop 22).take 6 = ["מה", "לנו", "לחוב", "בדמו", "של", "זה"]) ∧ ((imprint a).1 = (imprint b).1 ∧ (imprint a = imprint b ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [imprint]

end Talmud.BloodsAndTheSingleSeal
