import VerifiedTalmud.Catalog
/-! 25a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoOilReadings
open Catalog

def words : List String := ["ואיבעית", "אימא", "מדרבי", "אבהו", "דאמר", "רבי", "אבהו", "א\"ר", "יוחנן", "(דברים", "כו,", "יד)", "ולא", "בערתי", "ממנו", "בטמא", "ממנו", "אי", "אתה", "מבעיר", "אבל", "אתה", "מבעיר", "שמן", "של", "תרומה", "שנטמאת", "ואימא", "ממנו", "אי", "אתה", "מבעיר", "אבל", "אתה", "מבעיר", "שמן", "של", "קדש", "שנטמא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-abahu» then atWords ["דאמר", "רבי", "אבהו"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["א\"ר", "יוחנן"] else
  []

theorem premise :
    witness «rabbi-abahu» = [4] ∧
    witness «rabbi-yochanan-b-napacha» = [7] ∧
    atWords ["ממנו", "אי", "אתה", "מבעיר"] = [16, 28] ∧
    atWords ["אבל", "אתה", "מבעיר", "שמן", "של", "תרומה", "שנטמאת"] = [20] := by decide

theorem analysis :
    witness «rabbi-abahu» = [4] ∧
    witness «rabbi-yochanan-b-napacha» = [7] ∧
    atWords ["ואימא"] = [27] ∧
    atWords ["שמן", "של", "קדש", "שנטמא"] = [35] := by decide

end Talmud.TwoOilReadings
