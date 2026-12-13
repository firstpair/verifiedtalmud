import VerifiedTalmud.Catalog
/-! 10a:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.VillageIntent
open Catalog

def words : List String := ["תא", "שמע", "נבלת", "בהמה", "טמאה", "בכל", "מקום", "ונבלת", "עוף", "טהור", "והחלב", "בכפרים", "צריכים", "מחשבה", "ואינם", "צריכים", "הכשר", "ואי", "אמרת", "איסורו", "חישובו", "למה", "לי", "מחשבה", "הא", "מני", "רבי", "שמעון", "היא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shimon-bar-yochai» then atWords ["רבי", "שמעון"] else
  []

theorem premise :
    witness «shimon-bar-yochai» = [26] ∧
    atWords ["נבלת", "בהמה", "טמאה", "בכל", "מקום"] = [2] ∧
    atWords ["צריכים", "מחשבה", "ואינם", "צריכים", "הכשר"] = [12] := by decide

theorem analysis :
    witness «shimon-bar-yochai» = [26] ∧
    atWords ["איסורו", "חישובו", "למה", "לי", "מחשבה"] = [19] ∧
    atWords ["הא", "מני", "רבי", "שמעון", "היא"] = [24] := by decide

end Talmud.VillageIntent
