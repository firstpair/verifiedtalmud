import VerifiedTalmud.Catalog
/-! 75a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RoastingPhraseTwice
open Catalog

def words : List String := ["א\"ל", "והאמר", "רב", "חיננא", "סבא", "אמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "תנור", "שהסיקו", "וגרפו", "וצלה", "בו", "את", "הפסח", "אין", "זה", "צלי", "אש", "שנאמר", "(שמות", "יב,", "ח)", "צלי", "אש", "(שמות", "יב,", "ח)", "צלי", "אש", "שתי", "פעמי'"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["אמר", "רבי", "יוחנן"] else
  []

theorem premise :
    witness «rabbi-yochanan-b-napacha» = [8] ∧
    atWords ["תנור", "שהסיקו", "וגרפו"] = [11] ∧
    atWords ["אין", "זה", "צלי", "אש"] = [18] := by decide

theorem analysis :
    witness «rabbi-yochanan-b-napacha» = [8] ∧
    atWords ["צלי", "אש"] = [20, 26, 31] ∧
    atWords ["שתי", "פעמי'"] = [33] := by decide

end Talmud.RoastingPhraseTwice
