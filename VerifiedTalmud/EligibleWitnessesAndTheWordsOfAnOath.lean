import VerifiedTalmud.Catalog
/-! 35a:14, 35a:26. Assume both witnesses have been addressed. Require firsthand testimony and individual qualification of each member. Record a relationship that disqualifies a witness as failure of that member’s test. Distinguish a protected written name from a description whose referent is clear in this use. Model Abaye’s explanation and the contrast with heaven and earth. -/
namespace Talmud.EligibleWitnessesAndTheWordsOfAnOath
open Catalog

def paragraph14 : List String := ["אמר", "לשנים", "משביע", "אני", "עליכם:", "ת\"ר", "אמר", "לשנים", "משביע", "אני", "עליכם", "פלוני", "ופלוני", "אם", "אתם", "יודעין", "לי", "עדות", "שתבואו", "ותעידוני", "והן", "יודעין", "לו", "עדות", "עד", "מפי", "עד", "או", "שהיה", "אחד", "מהן", "קרוב", "או", "פסול", "יכול", "יהו", "חייבין", "ת\"ל", "(ויקרא", "ה,", "א)", "אם", "לא", "יגיד", "ונשא", "עונו", "בראוין", "להגדה", "הכתוב", "מדבר:"]
def paragraph26 : List String := ["באלף", "דלת", "ביוד", "הי", "בשדי", "בצבאות", "בחנון", "ורחום", "בארך", "אפים", "ברב", "חסד:"]
def context35ap29 : List String := ["אמר", "אביי", "מתניתין", "במי", "שהוא", "חנון"]
def context35ap28 : List String := ["אבל", "הגדול", "הגבור", "הנורא", "האדיר", "והחזק", "והאמיץ", "העזוז", "חנון", "ורחום", "ארך", "אפים", "ורב", "חסד", "הרי", "אלו", "נמחקין"]
def context35bp3 : List String := ["הכי", "השתא", "התם", "כיון", "דליכא", "מידי", "אחרינא", "דאיקרי", "רחום", "וחנון", "ודאי", "במי", "שהוא", "חנון", "ודאי", "במי", "שהוא", "רחום", "קאמר", "הכא", "כיון", "דאיכא", "שמים", "וארץ", "בשמים", "ובארץ", "קאמר"]
def words : List String := paragraph14 ++ paragraph26

def eligible (firstHand left right : Bool) := firstHand && left && right
def pointsToName (proper otherReferent : Bool) := proper || !otherReferent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context35ap29.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem whoCanReport (f a b : Bool) :
    ((words.drop 24).take 10 = ["עד", "מפי", "עד", "או", "שהיה", "אחד", "מהן", "קרוב", "או", "פסול"] ∧
     (words.drop 46).take 4 = ["בראוין", "להגדה", "הכתוב", "מדבר:"]) ∧
    (eligible f a b = false ↔ f = false ∨ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> cases b <;> decide

theorem epithets (n other : Bool) :
    (inPassage «abaye» = true ∧
     (context35ap28.drop 8).take 9 = ["חנון", "ורחום", "ארך", "אפים", "ורב", "חסד", "הרי", "אלו", "נמחקין"] ∧
     (context35bp3.drop 3).take 7 = ["כיון", "דליכא", "מידי", "אחרינא", "דאיקרי", "רחום", "וחנון"] ∧
     (words.drop 50).take 12 = ["באלף", "דלת", "ביוד", "הי", "בשדי", "בצבאות", "בחנון", "ורחום", "בארך", "אפים", "ברב", "חסד:"]) ∧
    (pointsToName n other ≠ n ↔ n = false ∧ other = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases other <;> decide

end Talmud.EligibleWitnessesAndTheWordsOfAnOath
