import VerifiedTalmud.Catalog
/-! 35a:13, 35a:14. Where impact with a rock remains an unrefuted alternative, even the known pursuer’s owner can demand evidence of causation. Assume that one of the two caused the injury. Record only whether an owner can be held, leaving the amount and the available animals open. -/
namespace Talmud.PursuitAndCompetingDenials
open Catalog

def paragraph13 : List String := ["מתני׳", "שור", "שהיה", "רודף", "אחר", "שור", "אחר", "והוזק", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "לא", "כי", "אלא", "בסלע", "לקה", "המוציא", "מחבירו", "עליו", "הראיה"]
def paragraph14 : List String := ["היו", "שנים", "רודפים", "אחר", "אחד", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "שורך", "הזיק"]
def context35bp1 : List String := ["שניהם", "פטורים", "אם", "היו", "שניהם", "של", "איש", "אחד", "שניהם", "חייבים"]
def words : List String := paragraph13 ++ paragraph14

def recovery (oxCertain oneOwner animalIdentified : Bool) :=
  oxCertain && (oneOwner || animalIdentified)

theorem rock (proved : Bool) :
    ((words.drop 12).take 11 = ["וזה", "אומר", "לא", "כי", "אלא", "בסלע", "לקה", "המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    ((recovery proved true true = true ↔ proved = true) ∧ recovery false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases proved <;> decide

theorem twoOwners (same : Bool) :
    ((context35bp1.drop 0).take 10 = ["שניהם", "פטורים", "אם", "היו", "שניהם", "של", "איש", "אחד", "שניהם", "חייבים"] ∧
     (words.drop 23).take 13 = ["היו", "שנים", "רודפים", "אחר", "אחד", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "שורך", "הזיק"]) ∧
    ((recovery true same false = true ↔ same = true) ∧ recovery true same true = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

end Talmud.PursuitAndCompetingDenials
