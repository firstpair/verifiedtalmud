import VerifiedTalmud.Catalog
/-! 63b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FirstWifeConversation
open Catalog

def words : List String := ["והא", "מתני", "ליה", "רב", "יהודה", "לרב", "יצחק", "בריה", "אין", "אדם", "מוצא", "קורת", "רוח", "אלא", "מאשתו", "ראשונה", "שנאמר", "(משלי", "ה,", "יח)", "יהי", "מקורך", "ברוך", "ושמח", "מאשת", "נעוריך", "וא\"ל", "כגון", "מאן", "כגון", "אמך", "מתקיף", "תקיפא", "ועבורי", "מיעברא", "במלה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «rav-yitzhak-b-rav-yehudah» then atWords ["לרב", "יצחק", "בריה"] else
  []

theorem premise :
    witness «rav-yehudah-b-yechezkel» = [3] ∧
    witness «rav-yitzhak-b-rav-yehudah» = [5] ∧
    atWords ["אין", "אדם", "מוצא", "קורת", "רוח", "אלא", "מאשתו", "ראשונה"] = [8] ∧
    atWords ["ושמח", "מאשת", "נעוריך"] = [23] := by decide

theorem analysis :
    witness «rav-yehudah-b-yechezkel» = [3] ∧
    witness «rav-yitzhak-b-rav-yehudah» = [5] ∧
    atWords ["כגון"] = [27, 29] ∧
    atWords ["כגון", "מאן", "כגון", "אמך"] = [27] := by decide

end Talmud.FirstWifeConversation
