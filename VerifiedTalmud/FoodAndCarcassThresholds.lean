import VerifiedTalmud.Catalog
/-! 117b:6–10. Use the two distinct volume thresholds. Allow the listed additions in the food test. The slaughtered non-kosher animal still convulsing without decapitation in this case fails the separate death test regardless of volume. On Rabbi Yehuda’s clause count the gathered meat residue itself. Distinguish the baraita’s covering, which can bring food up to measure but adds nothing to the stricter test. Compare equal amounts in the two roles. -/
namespace Talmud.FoodAndCarcassThresholds
open Catalog

def paragraph6 : List String := ["מתני׳", "העור", "והרוטב", "והקיפה", "והאלל", "והעצמות", "והגידין", "והקרנים", "והטלפים"]
def paragraph7 : List String := ["מצטרפין", "לטמא", "טומאת", "אוכלין", "אבל", "לא", "טומאת", "נבלות"]
def paragraph8 : List String := ["כיוצא", "בו", "השוחט", "בהמה", "טמאה", "לעובד", "כוכבים", "ומפרכסת", "מטמאה", "טומאת", "אוכלין", "אבל", "לא", "טומאת", "נבלות", "עד", "שתמות", "או", "עד", "שיתיז", "את", "ראשה", "ריבה", "לטמא", "טומאת", "אוכלין", "ממה", "שריבה", "לטמא", "טומאת", "נבלות"]
def paragraph9 : List String := ["ר'", "יהודה", "אומר", "האלל", "המכונס", "אם", "יש", "בו", "כזית", "במקום", "אחד", "חייב", "עליו:"]
def paragraph10 : List String := ["גמ׳", "תנינא", "להא", "דת\"ר", "שומרים", "לטומאה", "קלה", "ולא", "שומרים", "לטומאה", "חמורה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context117bp9 : List String := ["ר'", "יהודה", "אומר", "האלל", "המכונס", "אם", "יש", "בו", "כזית", "במקום", "אחד", "חייב", "עליו:"]
def food (meat attached egg : Nat) := egg ≤ meat + attached
def carcass (meat olive : Nat) (dead severed : Bool) :=
  (dead = true ∨ severed = true) ∧ olive ≤ meat
def residue (gathered : Bool) (n olive : Nat) := gathered = true ∧ olive ≤ n
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context117bp9.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (e m a o : Nat) :
    ((words.drop 1).take 3 = ["העור", "והרוטב", "והקיפה"] ∧
     (words.drop 9).take 4 = ["מצטרפין", "לטמא", "טומאת", "אוכלין"] ∧
     (words.drop 32).take 7 = ["עד", "שתמות", "או", "עד", "שיתיז", "את", "ראשה"]) ∧
    (e ≤ m + a → food m a e ∧ ¬ carcass m o false false) := by
  refine ⟨by decide, ?_⟩
  simp [food, carcass]

theorem consequence (m o a : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 51).take 8 = ["האלל", "המכונס", "אם", "יש", "בו", "כזית", "במקום", "אחד"] ∧
     (words.drop 65).take 7 = ["שומרים", "לטומאה", "קלה", "ולא", "שומרים", "לטומאה", "חמורה"]) ∧
    (m < o → o ≤ a → residue true a o ∧ ¬ carcass m o true false) := by
  refine ⟨by decide, ?_⟩
  simp [residue, carcass]
  omega

end Talmud.FoodAndCarcassThresholds
