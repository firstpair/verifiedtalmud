import VerifiedTalmud.Catalog
/-! 42b:8–10. The other food in each direction is the remaining member of the bread and appetizer pair. The first reading assigns the denial to bread and the second to the appetizer. Leave both readings available. -/
namespace Talmud.TwoAttachmentsOfTheCookedDishClause
open Catalog

def paragraph8 : List String := ["ברך", "על", "הפת", "פטר", "את", "הפרפרת", "על", "הפרפרת", "לא", "פטר", "את", "הפת", "ב\"ש", "אומרים", "אף", "לא", "מעשה", "קדרה:"]
def paragraph9 : List String := ["איבעיא", "להו", "ב\"ש", "ארישא", "פליגי", "או", "דילמא", "אסיפא", "פליגי", "דקאמר", "תנא", "קמא", "ברך", "על", "הפת", "פטר", "את", "הפרפרת", "וכ\"ש", "מעשה", "קדרה", "ואתי", "ב\"ש", "למימר", "לא", "מיבעיא", "פרפרת", "דלא", "פטרה", "להו", "פת", "אלא", "אפילו", "מעשה", "קדרה", "נמי", "לא", "פטרה", "או", "דילמא", "אסיפא", "פליגי", "דקתני", "ברך", "על", "הפרפרת", "לא", "פטר", "את", "הפת", "פת", "הוא", "דלא", "פטר", "אבל", "מעשה", "קדרה", "פטר", "ואתו", "ב\"ש", "למימר", "ואפי'", "מעשה", "קדרה", "נמי", "לא", "פטר"]
def paragraph10 : List String := ["תיקו:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Blessing where | bread | appetizer deriving DecidableEq
open Blessing
abbrev coversOther (b : Blessing) := b = bread
abbrev disputedSource (first : Bool) := if first then bread else appetizer

theorem textualCase  :
    ((words.drop 0).take 12 = ["ברך", "על", "הפת", "פטר", "את", "הפרפרת", "על", "הפרפרת", "לא", "פטר", "את", "הפת"]) ∧
    (coversOther bread ∧ ¬ coversOther appetizer) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 20).take 7 = ["ב\"ש", "ארישא", "פליגי", "או", "דילמא", "אסיפא", "פליגי"] ∧
     (words.drop 85).take 1 = ["תיקו:"]) ∧
    (disputedSource f ≠ disputedSource (!f) ∧ (disputedSource f = bread ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoAttachmentsOfTheCookedDishClause
