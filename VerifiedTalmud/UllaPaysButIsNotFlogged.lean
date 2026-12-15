import VerifiedTalmud.Catalog
/-! 32a:4–6. Wherever there is liability for money and lashes, one pays money and is not flogged, derived first from one who injures another. The first flag marks liability for money, the second for lashes. He is liable for five things: injury, pain, medical costs, loss of livelihood and humiliation, a stringency the other cases lack. Counting one head each, the total is five. -/
namespace Talmud.UllaPaysButIsNotFlogged
open Catalog

def paragraph4 : List String := ["אלמא", "קסבר", "עולא", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "מנא", "ליה", "לעולא", "הא", "גמר", "מחובל", "בחבירו", "מה", "חובל", "בחבירו", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "אף", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי"]
def paragraph5 : List String := ["מה", "לחובל", "בחבירו", "שכן", "חייב", "בחמשה", "דברים", "ואי", "ממונא", "לקולא", "שכן", "הותר", "מכללו", "בבית", "דין"]
def paragraph6 : List String := ["אלא", "גמר", "מעדים", "זוממין", "מה", "עדים", "זוממין", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "אף", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev flogged (money lashes : Bool) : Bool := lashes && !money
abbrev injurerHeads (injury pain healing idleness shame : Nat) : Nat := injury + pain + healing + idleness + shame

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 8).take 5 = ["ממונא", "משלם", "מילקא", "לא", "לקי"]) ∧
    (flogged true l = false ∧ flogged false true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 45).take 4 = ["שכן", "חייב", "בחמשה", "דברים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → injurerHeads a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold injurerHeads
  omega

end Talmud.UllaPaysButIsNotFlogged
