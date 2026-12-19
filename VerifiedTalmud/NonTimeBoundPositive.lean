import VerifiedTalmud.Catalog
/-! 34a:1–2. Listed. Mezuza, parapet, lost item, the nest. -/
namespace Talmud.NonTimeBoundPositive
open Catalog

def paragraph1 : List String := ["ותפילין"]
def paragraph2 : List String := ["ואיזוהי", "מצות", "עשה", "שלא", "הזמן", "גרמא", "מזוזה", "מעקה", "אבידה", "ושילוח", "הקן"]

def words : List String := paragraph1 ++ paragraph2
abbrev timeBound3553 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ותפילין"]) ∧
    (timeBound3553 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["מזוזה", "מעקה", "אבידה", "ושילוח", "הקן"]) ∧
    (timeBound3553 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonTimeBoundPositive
