import VerifiedTalmud.Catalog
/-! 10b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SixteenthCaseQuestion
open Catalog

def words : List String := ["ואע\"פ", "ששנו", "חכמים", "במשנתנו", "חמש", "עשרה", "יש", "לנו", "להוסיף", "שש", "עשרה", "כגון", "זו", "א\"ל", "ר\"ל", "לרבי", "יוחנן", "ללוי", "דאמר", "דאי", "נמי", "קתני", "לתני", "החולץ", "ליבמתו", "וחזר", "וקדשה", "ומת", "בלא", "בנים", "דמגו", "דאיהי", "אסורה", "צרתה", "נמי", "אסירא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-shimon-b-lakish» then atWords ["ר\"ל"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["לרבי", "יוחנן"] else
  if p = «levi-b-sisi» then atWords ["ללוי"] else
  []

theorem premise :
    witness «rabbi-shimon-b-lakish» = [14] ∧
    witness «rabbi-yochanan-b-napacha» = [15] ∧
    witness «levi-b-sisi» = [17] ∧
    atWords ["חמש", "עשרה"] = [4] ∧
    atWords ["להוסיף", "שש", "עשרה"] = [8] ∧
    atWords ["ללוי", "דאמר", "דאי", "נמי", "קתני"] = [17] := by decide

theorem analysis :
    witness «rabbi-shimon-b-lakish» = [14] ∧
    witness «rabbi-yochanan-b-napacha» = [15] ∧
    atWords ["וחזר", "וקדשה", "ומת", "בלא", "בנים"] = [25] ∧
    atWords ["דמגו", "דאיהי", "אסורה", "צרתה", "נמי", "אסירא"] = [30] := by decide

end Talmud.SixteenthCaseQuestion
