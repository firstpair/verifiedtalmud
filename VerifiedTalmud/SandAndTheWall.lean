import VerifiedTalmud.Catalog
/-! 7b:15–16. Let need be what protection requires. Sand, the smaller amount, suffices, and the deeds are more numerous than the sand. A true flag marks a Torah scholar, for whom the Torah is the wall. -/
namespace Talmud.SandAndTheWall
open Catalog

def paragraph15 : List String := ["אלא", "הכי", "קאמר", "אספרם", "למעשיהם", "של", "צדיקים", "מחול", "ירבון", "וקל", "וחומר", "ומה", "חול", "שמועט", "מגין", "על", "הים", "מעשיהם", "של", "צדיקים", "שהם", "מרובים", "לא", "כל", "שכן", "שמגינים", "עליהם"]
def paragraph16 : List String := ["כי", "אתא", "לקמיה", "דרבי", "יוחנן", "אמר", "ליה", "מאי", "טעמא", "לא", "תימא", "ליה", "מהא", "(שיר", "השירים", "ח,", "י)", "אני", "חומה", "ושדי", "כמגדלות", "אני", "חומה", "זו", "תורה", "ושדי", "כמגדלות"]

def words : List String := paragraph15 ++ paragraph16
abbrev needsGuarding (scholar : Bool) := !scholar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (need sand deeds : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["ומה", "חול", "שמועט", "מגין", "על", "הים"]) ∧
    (need ≤ sand → sand ≤ deeds → need ≤ deeds) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 4 = ["אני", "חומה", "זו", "תורה"]) ∧
    (needsGuarding s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SandAndTheWall
