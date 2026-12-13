import VerifiedTalmud.Catalog
/-! 47a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.LoavesAtTheTime
open Catalog

def words : List String := ["ורבי", "אלעזר", "בר'", "שמעון", "הכתיב", "זבח", "ההוא", "מיבעי", "ליה", "לכדרבי", "יוחנן", "דאמר", "ר'", "יוחנן", "הכל", "מודים", "שצריך", "שיהא", "לחם", "בשעת", "שחיטה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-elazar-b-shimon» then atWords ["ורבי", "אלעזר", "בר'", "שמעון"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["לכדרבי", "יוחנן"] else
  []

theorem premise :
    witness «rabbi-elazar-b-shimon» = [0] ∧
    witness «rabbi-yochanan-b-napacha» = [9] ∧
    atWords ["הכתיב", "זבח"] = [4] ∧
    atWords ["ההוא", "מיבעי", "ליה", "לכדרבי", "יוחנן"] = [6] := by decide

theorem analysis :
    witness «rabbi-elazar-b-shimon» = [0] ∧
    witness «rabbi-yochanan-b-napacha» = [9] ∧
    atWords ["הכל", "מודים", "שצריך", "שיהא", "לחם", "בשעת", "שחיטה"] = [14] := by decide

end Talmud.LoavesAtTheTime
