import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71b:1, 71b:5, 71b:18, 71b:20–21, 71b:22. The question follows the parental requirements and identification by the first judges. The answer treats this description as independently redundant. An observation supported on that basis cannot distinguish two global rules. Use distinct times. Assume maturation follows flight. The mishna distinguishes judgment already final at flight from an unfinished case. Fixing the wrong cutoff at maturation would change exactly the intervening interval. For Rabbi Shimon on the school of Menashe’s premise, compare an unchanged rank with a new lesser rank. Under the stated inclusion principle weak decrease covers both, exact equality only the first. Encode the mishna’s attributed evaluations of personal and collective benefit. Death and the pair wine and sleep follow the same polarity in this passage. This is a reading of the list. Use the same table for both personal and collective assessments. Gathering and quiet share the second column. Reversing either the group or the column flips the assessment, reversing both preserves it. -/
namespace Talmud.FlightFinalityAndReversedEvaluations
open Catalog

def paragraph1 : List String := ["דכוליה", "קרא", "יתירא", "הוא:"]
def paragraph5 : List String := ["מתני׳", "ברח", "עד", "שלא", "נגמר", "דינו", "ואחר", "כך", "הקיף", "זקן", "התחתון", "פטור", "ואם", "משנגמר", "דינו", "ברח", "ואחר", "כך", "הקיף", "זקן", "התחתון", "חייב:"]
def paragraph18 : List String := ["בשלמא", "אשת", "איש", "מעיקרא", "חנק", "והשתא", "חנק", "אלא", "רוצח", "מעיקרא", "חנק", "והשתא", "סייף", "קלה", "בחמורה", "מישך", "שייכא"]
def paragraph20 : List String := ["מתני׳", "בן", "סורר", "ומורה", "נידון", "על", "שם", "סופו", "ימות", "זכאי", "ואל", "ימות", "חייב", "שמיתתן", "של", "רשעים", "הנאה", "להן", "והנאה", "לעולם", "לצדיקים", "רע", "להן", "ורע", "לעולם"]
def paragraph21 : List String := ["יין", "ושינה", "לרשעים", "הנאה", "להן", "והנאה", "לעולם", "ולצדיקים", "רע", "להן", "ורע", "לעולם"]
def paragraph22 : List String := ["פיזור", "לרשעים", "הנאה", "להן", "והנאה", "לעולם", "ולצדיקים", "רע", "להן", "ורע", "לעולם", "כנוס", "לרשעים", "רע", "להן", "ורע", "לעולם", "ולצדיקים", "הנאה", "להן", "והנאה", "לעולם", "שקט", "לרשעים", "רע", "להן", "ורע", "לעולם", "לצדיקים", "הנאה", "להן", "והנאה", "לעולם:"]
def context71ap23 : List String := ["גמ׳", "שמעת", "מינה", "בעינן", "קרא", "כדכתיב", "שאני", "הכא"]
def context71ap21 : List String := ["מתני׳", "היה", "אחד", "מהם", "גידם", "או", "חיגר", "או", "אלם", "או", "סומא", "או", "חרש", "אינו", "נעשה", "בן", "סורר", "ומורה", "שנאמר", "(דברים", "כא,", "יט)", "ותפשו", "בו", "אביו", "ואמו", "ולא", "גדמין", "והוציאו", "אותו", "ולא", "חגרין", "ואמרו", "ולא", "אלמין", "בננו", "זה", "ולא", "סומין", "איננו", "שומע", "בקולנו", "ולא", "חרשין"]
def context71ap22 : List String := ["מתרין", "בו", "בפני", "שלשה", "ומלקין", "אותו", "חזר", "וקלקל", "נדון", "בעשרים", "ושלשה", "ואינו", "נסקל", "עד", "שיהו", "שם", "שלשה", "הראשונים", "שנאמר", "בננו", "זה", "זהו", "שלקה", "בפניכם:"]
def context71bp17 : List String := ["רבי", "שמעון", "סבר", "לה", "כתנא", "דבי", "מנשה", "דאמר", "כל", "מיתה", "האמורה", "לבני", "נח", "אינה", "אלא", "חנק"]
def context71bp15 : List String := ["אלא", "קלה", "בחמורה", "מישך", "שייכא"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph18 ++ paragraph20 ++ paragraph21 ++ paragraph22

def literalTest (redundant general : Bool) := redundant || general
def fixedBeforeFlight (judgment flight : Nat) := decide (judgment < flight)
def benefit (righteous gather : Bool) := righteous == gather

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context71bp17.drop 0).take 2 = ["רבי", "שמעון"]) else
  if p = «school-of-menashe-sanhedrin» then decide ((context71bp17.drop 4).take 3 = ["כתנא", "דבי", "מנשה"]) else
  false

theorem limitedEvidence (r : Bool) :
    ((context71ap23.drop 1).take 5 = ["שמעת", "מינה", "בעינן", "קרא", "כדכתיב"] ∧
     (context71ap21.drop 22).take 6 = ["ותפשו", "בו", "אביו", "ואמו", "ולא", "גדמין"] ∧
     (context71ap22.drop 13).take 5 = ["עד", "שיהו", "שם", "שלשה", "הראשונים"] ∧
     (words.drop 0).take 4 = ["דכוליה", "קרא", "יתירא", "הוא:"]) ∧
    (literalTest r true = literalTest r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem flight (f m j : Nat) :
    ((words.drop 5).take 5 = ["ברח", "עד", "שלא", "נגמר", "דינו"] ∧
     (words.drop 16).take 4 = ["ואם", "משנגמר", "דינו", "ברח"]) ∧
    (f < m → j ≠ f → (fixedBeforeFlight j f ≠ fixedBeforeFlight j m ↔ f < j ∧ j < m)) := by
  refine ⟨by decide, ?_⟩
  simp [fixedBeforeFlight] <;> omega

theorem containment (newRank oldRank : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «school-of-menashe-sanhedrin» = true ∧
     (context71bp15.drop 1).take 4 = ["קלה", "בחמורה", "מישך", "שייכא"] ∧
     (words.drop 27).take 6 = ["אשת", "איש", "מעיקרא", "חנק", "והשתא", "חנק"] ∧
     (words.drop 34).take 5 = ["רוצח", "מעיקרא", "חנק", "והשתא", "סייף"]) ∧
    (newRank < oldRank → newRank ≤ oldRank ∧ ¬ oldRank ≤ newRank) := by
  refine ⟨by decide, ?_⟩
  omega

theorem parallelStatements (r : Bool) :
    ((words.drop 47).take 4 = ["נידון", "על", "שם", "סופו"] ∧
     (words.drop 56).take 7 = ["שמיתתן", "של", "רשעים", "הנאה", "להן", "והנאה", "לעולם"] ∧
     (words.drop 68).take 7 = ["יין", "ושינה", "לרשעים", "הנאה", "להן", "והנאה", "לעולם"]) ∧
    ((benefit r false, benefit r false) = (true,true) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem reversal (r c : Bool) :
    ((words.drop 80).take 6 = ["פיזור", "לרשעים", "הנאה", "להן", "והנאה", "לעולם"] ∧
     (words.drop 91).take 6 = ["כנוס", "לרשעים", "רע", "להן", "ורע", "לעולם"] ∧
     (words.drop 102).take 6 = ["שקט", "לרשעים", "רע", "להן", "ורע", "לעולם"]) ∧
    (benefit r c ≠ benefit r (!c) ∧ benefit r c = benefit (!r) (!c)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.FlightFinalityAndReversedEvaluations
