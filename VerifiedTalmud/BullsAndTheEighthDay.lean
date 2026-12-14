import VerifiedTalmud.Catalog
/-! 47a:11–12. The first flag follows Rabbi Yehuda, the second records that the number decreases from day to day. On the eighth day the rams and sheep decrease too; he answered that the eighth day is a festival of its own. -/
namespace Talmud.BullsAndTheEighthDay
open Catalog

def paragraph11 : List String := ["לימא", "מסייע", "ליה", "הפרים", "האילים", "והכבשים", "מעכבין", "זה", "את", "זה", "ורבי", "יהודה", "אומר", "פרים", "אין", "מעכבין", "זה", "את", "זה", "שהרי", "מתמעטין", "והולכין"]
def paragraph12 : List String := ["אמרו", "לו", "והלא", "כולן", "מתמעטין", "והולכין", "בשמיני", "אמר", "להן", "שמיני", "רגל", "בפני", "עצמו", "הוא", "שכשם", "ששבעת", "ימי", "החג", "טעונין", "קרבן", "ושיר", "וברכה", "ולינה", "אף", "שמיני", "טעון", "קרבן", "ושיר", "וברכה", "ולינה"]

def words : List String := paragraph11 ++ paragraph12
abbrev bullsIndispensable (yehudaView decreasing : Bool) := !(yehudaView && decreasing)
def rams (day : Nat) : Nat := if day = 8 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 4 = ["ורבי", "יהודה", "אומר", "פרים"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["הפרים", "האילים", "והכבשים", "מעכבין", "זה", "את", "זה"]) ∧
    (bullsIndispensable false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 5 = ["והלא", "כולן", "מתמעטין", "והולכין", "בשמיני"]) ∧
    (rams 8 < rams 7 ∧ bullsIndispensable true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullsAndTheEighthDay
