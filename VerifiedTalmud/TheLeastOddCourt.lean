import VerifiedTalmud.Catalog
/-! 2b:1. Removing Joshua and Caleb from twelve leaves ten for each of the two congregations. Apply the stated two-seat increment before enforcing odd size. Prove feasibility as well as the lower bound. Generalize the arithmetic to two groups of equal size, two additional seats, then the odd seat. Assume everyone votes on one of two sides. If the winning margin is at least two, parity forces at least three. -/
namespace Talmud.TheLeastOddCourt
open Catalog

def words : List String := ["ואין", "בית", "דין", "שקול", "מוסיפין", "עליהם", "עוד", "אחד", "הרי", "כאן", "עשרים", "ושלשה"]
def context2ap15 : List String := ["ומנין", "לעדה", "שהיא", "עשרה", "שנאמר", "(במדבר", "יד,", "כז)", "עד", "מתי", "לעדה", "הרעה", "הזאת", "יצאו", "יהושע", "וכלב"]
def context2ap14 : List String := ["ומנין", "לקטנה", "שהיא", "של", "עשרים", "ושלשה", "שנאמר", "(במדבר", "לה,", "כד)", "ושפטו", "העדה", "והצילו", "העדה", "עדה", "שופטת", "ועדה", "מצלת", "הרי", "כאן", "עשרים"]
def context2ap16 : List String := ["ומנין", "להביא", "עוד", "שלשה", "ממשמע", "שנאמר", "(שמות", "כג,", "ב)", "לא", "תהיה", "אחרי", "רבים", "לרעות", "שומע", "אני", "שאהיה", "עמהם", "לטובה", "אם", "כן", "למה", "נאמר", "אחרי", "רבים", "להטות", "לא", "כהטייתך", "לטובה", "הטייתך", "לרעה", "הטייתך", "לטובה", "על", "פי", "אחד", "הטייתך", "לרעה", "על", "פי", "שנים"]


def meets (group size : Nat) : Prop := 2*group+2 ≤ size ∧ size % 2 = 1

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((context2ap15.drop 14).take 1 = ["יהושע"]) else
  if p = «caleb» then decide ((context2ap15.drop 15).take 1 = ["וכלב"]) else
  false

theorem minimum (n : Nat) :
    (inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (context2ap14.drop 14).take 7 = ["עדה", "שופטת", "ועדה", "מצלת", "הרי", "כאן", "עשרים"] ∧
     (context2ap16.drop 36).take 5 = ["הטייתך", "לרעה", "על", "פי", "שנים"] ∧
     (words.drop 4).take 8 = ["מוסיפין", "עליהם", "עוד", "אחד", "הרי", "כאן", "עשרים", "ושלשה"]) ∧
    (meets (12-2) 23 ∧ (meets (12-2) n → 23 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold meets
  omega

theorem noTie (yes no g : Nat) :
    ((words.drop 0).take 4 = ["ואין", "בית", "דין", "שקול"]) ∧
    (yes + no = 2*g + 3 → yes ≠ no ∧ (no + 2 ≤ yes → no + 3 ≤ yes)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheLeastOddCourt
