import VerifiedTalmud.Catalog
/-! 109b:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.DurationAtSea
open Catalog

def words : List String := ["אימור", "דפליגי", "לענין", "טומאה", "וטהרה", "לענין", "שבת", "מי", "שמעת", "להו", "אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "לא", "קשיא", "הא", "דאישתהי", "הא", "דלא", "אישתהי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-nahman-b-yitzhak» then atWords ["רב", "נחמן", "בר", "יצחק"] else
  []

theorem premise :
    witness «rav-nahman-b-yitzhak» = [12] ∧
    atWords ["לענין", "טומאה", "וטהרה"] = [2] ∧
    atWords ["לענין", "שבת", "מי", "שמעת", "להו"] = [5] := by decide

theorem analysis :
    witness «rav-nahman-b-yitzhak» = [12] ∧
    atWords ["הא", "דאישתהי"] = [18] ∧
    atWords ["הא", "דלא", "אישתהי"] = [20] := by decide

end Talmud.DurationAtSea
