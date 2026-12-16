import VerifiedTalmud.Catalog
/-! 110a:15–16. The Mishnah’s case separates the readings. Payment of principal clears this impediment while the additional fifth remains owed. Numbers 5:7 distinguishes the principal from its supplement. The rejected alternative differs exactly when the two payment statuses differ. -/
namespace Talmud.PrincipalAndTheAdditionalFifthInRestitution
open Catalog

def paragraph15 : List String := ["תניא", "אידך", "אשם", "זה", "קרן", "המושב", "זה", "חומש", "או", "אינו", "אלא", "אשם", "זה", "חומש", "למאי", "נפקא", "מינה", "לאפוקי", "ממתניתין", "דתנן", "נתן", "לו", "את", "הקרן", "ולא", "נתן", "לו", "את", "החומש", "אין", "החומש", "מעכב", "אדרבה", "חומש", "מעכב"]
def paragraph16 : List String := ["כשהוא", "אומר", "(במדבר", "ה,", "ז)", "והשיב", "את", "אשמו", "בראשו", "וחמישיתו", "הוי", "אומר", "אשם", "זה", "קרן"]

def words : List String := paragraph15 ++ paragraph16
abbrev clears126 (principalReading paidPrincipal paidFifth : Bool) := if principalReading then paidPrincipal else paidFifth

theorem textualCase  :
    ((words.drop 2).take 6 = ["אשם", "זה", "קרן", "המושב", "זה", "חומש"] ∧
     (words.drop 20).take 12 = ["נתן", "לו", "את", "הקרן", "ולא", "נתן", "לו", "את", "החומש", "אין", "החומש", "מעכב"]) ∧
    (clears126 true true false = true ∧ clears126 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p f : Bool) :
    ((words.drop 40).take 5 = ["והשיב", "את", "אשמו", "בראשו", "וחמישיתו"] ∧
     (words.drop 45).take 5 = ["הוי", "אומר", "אשם", "זה", "קרן"]) ∧
    (clears126 true p f ≠ clears126 false p f ↔ p ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.PrincipalAndTheAdditionalFifthInRestitution
