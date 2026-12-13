import VerifiedTalmud.Catalog
/-! 77a:2. Compare the sunset condition on its own with the same condition plus Sabbath need. Only a vow still within the time limit but lacking Sabbath need separates the tests. Given a time before sunset, moving to sunset changes the combined test precisely if the need condition holds. This isolates the force of Rav Ashi’s question. -/
namespace Talmud.AshiAndTheSunsetObjection
open Catalog

def words : List String := ["ת\"ש", "דתני", "רב", "זוטי", "דבי", "רב", "פפי", "אין", "מפירין", "נדרים", "אלא", "לצורך", "השבת", "אמר", "רב", "אשי", "הא", "לא", "תנן", "הכי", "נדרה", "עם", "חשיכה", "מפר", "לה", "עד", "שלא", "תחשך", "ואי", "אמרת", "לצורך", "השבת", "אין", "שלא", "לצורך", "השבת", "לא", "מאי", "איריא", "חשכה", "אפי'", "בתוך", "היום", "אינו", "יכול", "להפר", "דשלא", "לצורך"]

def timeOnly (t sunset : Nat) := decide (t < sunset)
def narrow (t sunset : Nat) (need : Bool) := timeOnly t sunset && need

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 14).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (t s : Nat) (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 6 = ["אין", "מפירין", "נדרים", "אלא", "לצורך", "השבת"] ∧
     (words.drop 23).take 5 = ["מפר", "לה", "עד", "שלא", "תחשך"]) ∧
    (timeOnly t s ≠ narrow t s n ↔ t < s ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> simp [narrow,timeOnly]

theorem consequence (t s : Nat) (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 37).take 3 = ["מאי", "איריא", "חשכה"] ∧
     (words.drop 41).take 7 = ["בתוך", "היום", "אינו", "יכול", "להפר", "דשלא", "לצורך"]) ∧
    (t < s → (narrow t s n ≠ narrow s s n ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  intro h; simp [narrow,timeOnly,h]

end Talmud.AshiAndTheSunsetObjection
