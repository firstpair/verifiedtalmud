import VerifiedTalmud.Catalog
/-! 72b:10–11. The first flag says she sees blood again that day, the second that relations took place; her touch and relations are suspended until it is known whether she sees again. The flag says the man intended relations with a woman in a forbidden state. Beit Hillel call immersing the next day and having relations bad practice in any case; Rabbi Yehuda objects that this man did not intend a forbidden act. -/
namespace Talmud.SuspendedTouchAndBadPractice
open Catalog

def paragraph10 : List String := ["מגען", "ובעילתן", "תלויין", "מאי", "לאו", "דברי", "הכל", "היא"]
def paragraph11 : List String := ["לא", "ב\"ה", "היא", "דתניא", "אמר", "להם", "רבי", "יהודה", "לב\"ה", "וכי", "לזו", "אתם", "קורין", "תרבות", "רעה", "והלא", "לא", "נתכוון", "זה", "אלא", "לבעול", "את", "הנדה", "נדה", "ס\"ד"]

def words : List String := paragraph10 ++ paragraph11
abbrev partnerImpure (sawAgain hadRelations : Bool) : Bool := sawAgain && hadRelations
abbrev calledBadPractice (p : Person) (meantForbidden : Bool) : Bool := if p = «rabbi-yehudah-b-ilai» then meantForbidden else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["מגען", "ובעילתן", "תלויין"]) ∧
    (partnerImpure a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 6 = ["וכי", "לזו", "אתם", "קורין", "תרבות", "רעה"]) ∧
    (calledBadPractice «rabbi-yehudah-b-ilai» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SuspendedTouchAndBadPractice
