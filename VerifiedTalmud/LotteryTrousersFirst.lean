import VerifiedTalmud.Catalog
/-! 25a:1–2. A true flag marks a priest who won the lottery. The answer limits the report to those who did not win. Positions in the order of dressing are natural numbers. The trousers must come before any other garment. -/
namespace Talmud.LotteryTrousersFirst
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "באותן", "שזכו", "לפייס", "אמר", "רב", "הונא", "בר", "יהודה", "אמר", "רב", "ששת", "לא", "באותן", "שלא", "זכו", "לפייס"]
def paragraph2 : List String := ["הכי", "נמי", "מסתברא", "דאי", "ס\"ד", "באותן", "שזכו", "לפייס", "לא", "היו", "מניחין", "עליהן", "אלא", "מכנסים", "בלבד", "והתניא", "מניין", "שלא", "יהא", "דבר", "קודם", "למכנסים", "תלמוד", "לומר", "(ויקרא", "טז,", "ד)", "ומכנסי", "בד", "יהיו", "על", "בשרו"]

def words : List String := paragraph1 ++ paragraph2
abbrev validOrder (trousersAt otherAt : Nat) := decide (trousersAt < otherAt)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 7).take 3 = ["הונא", "בר", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 12).take 1 = ["ששת"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 4 = ["באותן", "שלא", "זכו", "לפייס"]) ∧
    ((!w) = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t o : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 34).take 6 = ["מניין", "שלא", "יהא", "דבר", "קודם", "למכנסים"]) ∧
    (validOrder t o = true ↔ t < o) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.LotteryTrousersFirst
