import VerifiedTalmud.Catalog
/-! 56a:6. A true first flag selects that view. The second flag marks a probe with a nail instead of the hand. Rabbi Yoḥanan allows both methods. The only excluded combination is a nail under the stricter view. -/
namespace Talmud.ProbeByHandOrNail
open Catalog

def words : List String := ["כי", "סליק", "לנהרדעא", "שלח", "להו", "דברים", "שאמרתי", "לפניכם", "טעות", "הן", "בידי", "ברם", "כך", "אמרו", "משמיה", "דרבי", "שמעון", "בן", "לקיש", "בודקין", "לחולדה", "ביד", "אבל", "לא", "במסמר", "ורבי", "יוחנן", "אמר", "אף", "במסמר"]

abbrev allowed (strict byNail : Bool) := !byNail || !strict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 6 = ["בודקין", "לחולדה", "ביד", "אבל", "לא", "במסמר"]) ∧
    (allowed true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["ורבי", "יוחנן", "אמר", "אף", "במסמר"]) ∧
    (allowed s n = false ↔ s = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.ProbeByHandOrNail
