import VerifiedTalmud.Catalog
/-! 35a:2, 35a:3. Fix an even value in units. The quoted rule halves it regardless of whose chronology is asserted. The preceding dispute between Rav and Shmuel concerns deeds dated alike. The sentence continues on 35b. Both parties to an exchange have an independent connection through successive ownership of the mother. Exclusive rival histories lack this shared feature. -/
namespace Talmud.OffspringOnTheDayOfExchange
open Catalog

def paragraph2 : List String := ["ומאי", "שנא", "מהא", "דתנן", "המחליף", "פרה", "בחמור", "וילדה", "וכן", "המוכר", "שפחתו", "וילדה", "זה", "אומר", "עד", "שלא", "מכרתי", "ילדה", "וזה", "אומר", "משלקחתי", "ילדה", "יחלוקו"]
def paragraph3 : List String := ["התם", "להאי"]
def context35ap1 : List String := ["דרב", "אמר", "יחלוקו", "ושמואל", "אמר", "שודא", "דדייני", "התם", "ליכא", "למיקם", "עלה", "דמילתא", "הכא", "איכא", "למיקם", "עלה", "דמילתא"]
def context35bp1 : List String := ["אית", "ליה", "דררא", "דממונא", "ולההוא", "אית", "ליה", "דררא", "דממונא", "הכא", "אי", "דמר", "לא", "דמר", "ואי", "דמר", "לא", "דמר"]
def words : List String := paragraph2 ++ paragraph3

def buyerShare (units : Nat) := units / 2
def jointInterest (prior later : Bool) := prior && later

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context35ap1.drop 0).take 3 = ["דרב", "אמר", "יחלוקו"]) else
  if p = «shmuel-(amora)» then decide ((context35ap1.drop 3).take 4 = ["ושמואל", "אמר", "שודא", "דדייני"]) else
  false

theorem division (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 4 = ["המחליף", "פרה", "בחמור", "וילדה"] ∧
     (words.drop 12).take 11 = ["זה", "אומר", "עד", "שלא", "מכרתי", "ילדה", "וזה", "אומר", "משלקחתי", "ילדה", "יחלוקו"]) ∧
    (buyerShare (2*n) = n ∧ 2*n - buyerShare (2*n) = n) := by
  refine ⟨by decide, ?_⟩
  unfold buyerShare
  omega

theorem successiveInterests (one : Bool) :
    ((context35bp1.drop 0).take 9 = ["אית", "ליה", "דררא", "דממונא", "ולההוא", "אית", "ליה", "דררא", "דממונא"] ∧
     (words.drop 23).take 2 = ["התם", "להאי"]) ∧
    (jointInterest true true = true ∧ jointInterest one (!one) = false) := by
  refine ⟨by decide, ?_⟩
  cases one <;> decide

end Talmud.OffspringOnTheDayOfExchange
