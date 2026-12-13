import VerifiedTalmud.Catalog
/-! 29a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoFarewellFormulas
open Catalog

def words : List String := ["הנפטר", "מן", "החי", "לא", "יאמר", "לו", "לך", "בשלום", "אלא", "לך", "לשלום", "שהרי", "דוד", "שאמר", "לאבשלום", "(שמואל", "ב", "טו,", "ט)", "לך", "בשלום", "הלך", "ונתלה", "יתרו", "שאמר", "למשה", "(שמות", "ד,", "יח)", "לך", "לשלום", "הלך", "והצליח"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-david» then atWords ["דוד"] else
  if p = «absalom» then atWords ["לאבשלום"] else
  if p = «yitro» then atWords ["יתרו"] else
  if p = «moses» then atWords ["למשה"] else
  []

theorem david :
    witness «king-david» = [12] ∧
    witness «absalom» = [14] ∧
    atWords ["לך", "בשלום"] = [6, 19] ∧
    atWords ["הלך", "ונתלה"] = [21] := by decide

theorem jethro :
    witness «yitro» = [23] ∧
    witness «moses» = [25] ∧
    atWords ["לך", "לשלום"] = [9, 29] ∧
    atWords ["הלך", "והצליח"] = [31] := by decide

end Talmud.TwoFarewellFormulas
