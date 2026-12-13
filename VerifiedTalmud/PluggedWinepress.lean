import VerifiedTalmud.Catalog
/-! 55b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PluggedWinepress
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "הונא", "יין", "כיון", "שהתחיל", "להמשך", "עושה", "יין", "נסך", "תנן", "לוקחים", "גת", "בעוטה", "מן", "העובד", "כוכבים", "ואע\"פ", "שנטל", "בידו", "ונתן", "לתפוח", "א\"ר", "הונא", "בגת", "פקוקה", "ומלאה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["הונא"] else
  []

theorem threshold :
    witness «rav-huna» = [3, 24] ∧
    atWords ["יין", "כיון", "שהתחיל", "להמשך"] = [4] ∧
    atWords ["עושה", "יין", "נסך"] = [8] := by decide

theorem answer :
    witness «rav-huna» = [3, 24] ∧
    atWords ["הונא"] = [3, 24] ∧
    atWords ["בגת", "פקוקה", "ומלאה"] = [25] := by decide

end Talmud.PluggedWinepress
