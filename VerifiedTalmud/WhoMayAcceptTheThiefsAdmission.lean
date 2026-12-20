import VerifiedTalmud.Catalog
/-! 108b:7–8, 108b:13–14, 108b:15–16. Keep the admission before the keeper’s witnesses. Model the two unresolved readings of the owners’ standing, withdrawal on payment or continuing to pursue the claim on behalf of both. In the two mishna cases fix proof either by witnesses or by voluntary confession. Count the additional fifth and offering separately, including the bracketed reading of the lost-item clause. Compare ordinary receipt with the separate duty to direct stolen value to others and with the extended vow in the next clause. Test unrestricted retention only, leaving inheritance transfer mechanics aside. -/
namespace Talmud.WhoMayAcceptTheThiefsAdmission
open Catalog

def paragraph7 : List String := ["תבעוהו", "בעלים", "לשומר", "ושילם", "והוכר", "הגנב", "תבעוהו", "בעלים", "והודה", "תבעו", "שומר", "וכפר", "והביא", "עדים", "נפטר", "גנב", "בהודאת", "בעלים", "או", "לא"]
def paragraph8 : List String := ["מי", "אמרינן", "מצי", "אמר", "ליה", "שומר", "לבעלים", "אתון", "כיון", "דשקליתו", "לכו", "דמי", "אסתליקתו", "לכו", "מהכא", "או", "דלמא", "מצי", "אמרי", "ליה", "כי", "היכי", "דאת", "עבדת", "לן", "מילתא", "אנן", "נמי", "עבדינן", "לך", "טרחינן", "בתר", "גנבא", "שקלנא", "אנן", "דידן", "ושקול", "את", "דידך", "תיקו"]
def paragraph13 : List String := ["מתני׳", "היכן", "פקדוני", "אמר", "לו", "אבד", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שאכלו", "משלם", "קרן", "[הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם]"]
def paragraph14 : List String := ["היכן", "פקדוני", "אמר", "לו", "נגנב", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שגנבו", "משלם", "תשלומי", "כפל", "הודה", "מעצמו", "משלם", "קרן", "חומש", "ואשם"]
def paragraph15 : List String := ["הגוזל", "את", "אביו", "ונשבע", "לו", "ומת", "הרי", "זה", "משלם", "קרן", "וחומש", "ואשם", "לבניו", "או", "לאחיו", "ואם", "אינו", "רוצה", "או", "שאין", "לו", "לוה", "ובעלי", "חוב", "באין", "ונפרעים"]
def paragraph16 : List String := ["האומר", "לבנו", "קונם", "אי", "אתה", "נהנה", "משלי", "אם", "מת", "ירשנו"]
def context109ap1 : List String := ["בחייו", "ובמותו", "אם", "מת", "לא", "ירשנו", "ויחזיר", "לבניו", "או", "לאחיו", "ואם", "אין", "לו", "לוה", "ובעלי", "חוב", "באים", "ונפרעים:"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

def effective (paid stillRepresenting : Bool) := !paid || stillRepresenting
def multiplier (theft evidence : Bool) : Nat := if theft && evidence then 2 else 1
def fifthAndOffering (confessed : Bool) := confessed
def inherits (extendsPastDeath owesRestitution : Bool) := !extendsPastDeath && !owesRestitution

theorem standing (paid : Bool) :
    ((words.drop 14).take 6 = ["נפטר", "גנב", "בהודאת", "בעלים", "או", "לא"] ∧
     (words.drop 50).take 10 = ["טרחינן", "בתר", "גנבא", "שקלנא", "אנן", "דידן", "ושקול", "את", "דידך", "תיקו"]) ∧
    ((effective paid true ≠ effective paid false ↔ paid = true) ∧ effective false true = effective false false) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> decide

theorem oaths (proofByWitness : Bool) :
    ((words.drop 65).take 5 = ["אבד", "משביעך", "אני", "ואמר", "אמן"] ∧
     (words.drop 86).take 5 = ["נגנב", "משביעך", "אני", "ואמר", "אמן"]) ∧
    ((multiplier true proofByWitness ≠ multiplier false proofByWitness ↔ proofByWitness = true) ∧ fifthAndOffering (!proofByWitness) = !proofByWitness) := by
  refine ⟨by decide, ?_⟩
  cases proofByWitness <;> decide

theorem estate (vow owed : Bool) :
    ((context109ap1.drop 0).take 6 = ["בחייו", "ובמותו", "אם", "מת", "לא", "ירשנו"] ∧
     (words.drop 104).take 6 = ["הגוזל", "את", "אביו", "ונשבע", "לו", "ומת"] ∧
     (words.drop 130).take 10 = ["האומר", "לבנו", "קונם", "אי", "אתה", "נהנה", "משלי", "אם", "מת", "ירשנו"]) ∧
    ((inherits vow owed = true ↔ vow = false ∧ owed = false) ∧ inherits true false = inherits false true) := by
  refine ⟨by decide, ?_⟩
  cases vow <;> cases owed <;> decide

end Talmud.WhoMayAcceptTheThiefsAdmission
