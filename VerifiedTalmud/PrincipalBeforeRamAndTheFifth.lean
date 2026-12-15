import VerifiedTalmud.Catalog
/-! 111a:15–20. Use distinct event times and require both acts. The principal must already have been paid when the ram is brought. Use the shared rule for both cases after fixing proper order. The pair records eligibility for atonement and whether the fifth remains owed. -/
namespace Talmud.PrincipalBeforeRamAndTheFifth
open Catalog

def paragraph15 : List String := ["נתן", "לו", "את", "הקרן", "וכו':", "ת\"ר", "מנין", "שאם", "הביא", "מעילתו", "ולא", "הביא", "אשמו", "אשמו", "ולא", "הביא", "מעילתו", "שלא", "יצא"]
def paragraph16 : List String := ["תלמוד", "לומר", "(ויקרא", "ה,", "טז)", "באיל", "האשם", "ונסלח", "לו"]
def paragraph17 : List String := ["ומנין", "שאם", "הביא", "אשמו", "עד", "שלא", "הביא", "מעילתו", "שלא", "יצא", "תלמוד", "לומר", "באיל", "האשם", "האשם", "בכבר"]
def paragraph18 : List String := ["יכול", "כשם", "שאיל", "ואשם", "מעכבים", "כך", "חומש", "מעכב", "תלמוד", "לומר", "באיל", "האשם", "ונסלח", "לו", "איל", "ואשם", "מעכבים", "בהקדש", "ואין", "חומש", "מעכב"]
def paragraph19 : List String := ["וילמד", "הקדש", "מהדיוט", "והדיוט", "מהקדש"]
def paragraph20 : List String := ["הקדש", "מהדיוט", "מה", "אשם", "דהתם", "קרן", "אף", "אשם", "דהכא", "קרן", "והדיוט", "מהקדש", "מה", "הקדש", "אין", "חומש", "מעכב", "אף", "הדיוט", "נמי", "אין", "חומש", "מעכב:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev effective (paid offered : Bool) (payment ram : Nat) := paid = true ∧ offered = true ∧ payment < ram
abbrev settlement (principal animal fifth : Bool) := (principal && animal, !fifth)

theorem textualCase (p a : Bool) (t r : Nat) :
    ((words.drop 9).take 10 = ["מעילתו", "ולא", "הביא", "אשמו", "אשמו", "ולא", "הביא", "מעילתו", "שלא", "יצא"] ∧
     (words.drop 42).take 2 = ["האשם", "בכבר"]) ∧
    (effective p a t r → ¬ effective p a r t) := by
  refine ⟨by decide, ?_⟩
  unfold effective
  omega

theorem consequence (p a : Bool) :
    ((words.drop 58).take 7 = ["איל", "ואשם", "מעכבים", "בהקדש", "ואין", "חומש", "מעכב"] ∧
     (words.drop 82).take 11 = ["מה", "הקדש", "אין", "חומש", "מעכב", "אף", "הדיוט", "נמי", "אין", "חומש", "מעכב:"]) ∧
    ((settlement p a false).1 = (settlement p a true).1 ∧ settlement true true false = (true,true) ∧ settlement true true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.PrincipalBeforeRamAndTheFifth
