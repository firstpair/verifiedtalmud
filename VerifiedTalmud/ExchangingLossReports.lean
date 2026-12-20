import VerifiedTalmud.Catalog
/-! 49a:7–8, 49a:9, 49a:12. Each of the five true causes can be replaced by four others. Exclude negligence. None of these accidental losses or the complete denial changes the payment owed by the unpaid custodian. Take the stated additional fifth to be one of five units of the enlarged total. For a principal of four equal units compare the two monetary amounts. The guilt-offering is a separate obligation. All five ordinary loss reports leave the borrower liable to pay. Complete denial changes that obligation. This distinguishes the borrower from the unpaid custodian for the oath offering. -/
namespace Talmud.ExchangingLossReports
open Catalog

def paragraph7 : List String := ["אמר", "לשומר", "חנם", "היכן", "שורי", "אמר", "לו", "מת", "והוא", "שנשבר", "או", "נשבה", "או", "נגנב", "או", "אבד", "נשבר", "והוא", "שמת", "או", "נשבה", "או", "נגנב", "או", "אבד", "נשבה", "והוא", "שמת", "או", "נשבר", "או", "נגנב", "או", "אבד", "נגנב", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "אבד", "אבד", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def paragraph8 : List String := ["היכן", "שורי", "אמר", "לו", "איני", "יודע", "מה", "אתה", "סח", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב", "או", "אבד", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def paragraph9 : List String := ["היכן", "שורי", "אמר", "לו", "אבד", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שאכלו", "משלם", "את", "הקרן", "הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]
def paragraph12 : List String := ["אמר", "לשואל", "היכן", "שורי", "אמר", "לו"]
def context49ap5 : List String := ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"]
def context49bp1 : List String := ["מת", "והוא", "שנשבר", "או", "נשבה", "או", "נגנב", "או", "אבד", "נשבר", "והוא", "שמת", "או", "נשבה", "או", "נגנב", "או", "אבד", "נשבה", "והוא", "שמת", "או", "נשבר", "או", "נגנב", "או", "אבד", "נגנב", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "אבד", "אבד", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def context49bp2 : List String := ["היכן", "שורי", "אמר", "לו", "איני", "יודע", "מה", "אתה", "סח", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב", "או", "נאבד", "משביעך", "אני", "ואמר", "אמן", "חייב"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12

inductive Cause where
  | death | injury | captured | stolen | lost
  deriving DecidableEq
def changesPayment (borrower denies : Bool) := borrower && denies
def reports := [Cause.death, .injury, .captured, .stolen, .lost]
def changes := reports.flatMap fun x => reports.filter (fun y => y != x)

theorem twentySubstitutions :
    ((context49ap5.drop 0).take 9 = ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"] ∧
     (words.drop 0).take 5 = ["אמר", "לשומר", "חנם", "היכן", "שורי"] ∧
     (words.drop 61).take 5 = ["איני", "יודע", "מה", "אתה", "סח"]) ∧
    (reports.Nodup ∧ changes.length = 20 ∧ changesPayment false true = false ∧ changesPayment false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem admissionOrWitnesses (u : Nat) :
    ((words.drop 90).take 7 = ["והעדים", "מעידים", "אותו", "שאכלו", "משלם", "את", "הקרן"] ∧
     (words.drop 97).take 6 = ["הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]) ∧
    (5*u - 4*u = u ∧ (5*u > 4*u ↔ u > 0)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem borrowerInstead (b : Bool) :
    ((context49ap5.drop 0).take 9 = ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"] ∧
     (context49bp1.drop 45).take 5 = ["משביעך", "אני", "ואמר", "אמן", "פטור"] ∧
     (context49bp2.drop 19).take 5 = ["משביעך", "אני", "ואמר", "אמן", "חייב"] ∧
     (words.drop 103).take 6 = ["אמר", "לשואל", "היכן", "שורי", "אמר", "לו"]) ∧
    (changesPayment b false = false ∧ (changesPayment b true ≠ changesPayment false true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ExchangingLossReports
