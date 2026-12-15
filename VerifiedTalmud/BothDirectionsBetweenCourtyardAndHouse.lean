import VerifiedTalmud.Catalog
/-! 62a:13. The relation includes only the two directions named in the courtyard ruling. A move within one category is outside the enumeration. No prohibition on such a move follows. -/
namespace Talmud.BothDirectionsBetweenCourtyardAndHouse
open Catalog

def words : List String := ["גופא", "חצירו", "של", "עובד", "כוכבים", "הרי", "הוא", "כדיר", "של", "בהמה", "ומותר", "להכניס", "ולהוציא", "מן", "חצר", "לבתים", "ומן", "בתים", "לחצר"]

inductive Place57 where | yard | house deriving DecidableEq
open Place57
abbrev listed57 (a b : Place57) := (a = yard ∧ b = house) ∨ (a = house ∧ b = yard)

theorem textualCase (a b : Place57) :
    ((words.drop 10).take 9 = ["ומותר", "להכניס", "ולהוציא", "מן", "חצר", "לבתים", "ומן", "בתים", "לחצר"]) ∧
    (listed57 a b ↔ listed57 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Place57) :
    ((words.drop 13).take 6 = ["מן", "חצר", "לבתים", "ומן", "בתים", "לחצר"]) ∧
    (listed57 a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BothDirectionsBetweenCourtyardAndHouse
