import VerifiedTalmud.Catalog
/-! 37a:14–15. He places the stolen item among them and withdraws, paying only once, since money is not taken from him on a doubt. The number is the claimants; the flag that he admits owing each. ר"ט is taken as Rabbi Tarfon, as the English reads. If he says to two people “I robbed one of you of a maneh and do not know which”, he gives a maneh to each. -/
namespace Talmud.RobbedOneOfFive
open Catalog

def paragraph14 : List String := ["ורמינהי", "גזל", "אחד", "מחמשה", "ואינו", "יודע", "איזה", "מהן", "גזל", "זה", "אומר", "אותי", "גזל", "וזה", "אומר", "אותי", "גזל", "מניח", "גזילה", "ביניהם", "ומסתלק", "דברי", "ר\"ט", "אלמא", "מספיקא", "לא", "מפקינן", "ממונא", "ואמרינן", "אוקים", "ממונא", "בחזקת", "מריה"]
def paragraph15 : List String := ["וממאי", "דמתני'", "דהכא", "ר\"ט", "היא", "דקתני", "עלה", "דההיא", "מודה", "ר\"ט", "באומר", "לשנים", "גזלתי", "לאחד", "מכם", "מנה", "ואיני", "יודע", "איזה", "מכם", "שנותן", "לזה", "מנה", "ולזה", "מנה"]

def words : List String := paragraph14 ++ paragraph15
abbrev payments (claimants : Nat) (admitsDebt : Bool) : Nat := if admitsDebt then claimants else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 21).take 2 = ["דברי", "ר\"ט"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 17).take 4 = ["מניח", "גזילה", "ביניהם", "ומסתלק"]) ∧
    (payments n false = 1) := by
  refine ⟨by decide, ?_⟩
  simp [payments]

theorem consequence (n : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 53).take 5 = ["שנותן", "לזה", "מנה", "ולזה", "מנה"]) ∧
    (payments 2 true = 2 ∧ payments n true = n) := by
  refine ⟨by decide, ?_⟩
  simp [payments]

end Talmud.RobbedOneOfFive
