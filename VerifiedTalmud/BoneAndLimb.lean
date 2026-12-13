import VerifiedTalmud.Catalog
/-! 54a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BoneAndLimb
open Catalog

def words : List String := ["דאמר", "מר", "טומאה", "בוקעת", "ועולה", "בוקעת", "ויורדת", "ואילו", "גבי", "נגיעה", "אמר", "רב", "יהודה", "תניא", "(במדבר", "יט,", "טז)", "(וכל)", "הנוגע", "בעצם", "או", "בחלל", "בעצם", "זה", "עצם", "כשעורה", "או", "בחלל", "זה", "אבר", "הנחלל", "מן", "החי", "ואין", "בו", "להעלות", "ארוכה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  []

theorem premise :
    witness «rav-yehudah-b-yechezkel» = [11] ∧
    atWords ["הנוגע", "בעצם", "או", "בחלל"] = [18] ∧
    atWords ["בעצם", "זה", "עצם", "כשעורה"] = [22] := by decide

theorem analysis :
    witness «rav-yehudah-b-yechezkel» = [11] ∧
    atWords ["או", "בחלל", "זה", "אבר", "הנחלל", "מן", "החי"] = [26] ∧
    atWords ["ואין", "בו", "להעלות", "ארוכה"] = [33] := by decide

end Talmud.BoneAndLimb
