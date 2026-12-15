import VerifiedTalmud.Catalog
/-! 34b:9. The first flag marks a calf slaughtered for idol worship, the second the view that permits such an animal. On that view the calf is not forbidden. Reish Lakish himself permits it; only on the opposite view does slaughter for idol worship forbid the calf. Rabbi Shimon bar Elyakim is not in the catalog and is left unnamed. -/
namespace Talmud.WhatOfCalvesSlaughteredForIdols
open Catalog

def words : List String := ["א\"ל", "ר\"ש", "בר", "אליקים", "לר\"ש", "בן", "לקיש", "כי", "נשחטין", "לעבודת", "כוכבים", "מאי", "הוי", "והא", "את", "הוא", "דשרי"]

abbrev forbiddenCalf (slaughteredForIdol permitsView : Bool) : Bool := slaughteredForIdol && !permitsView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["לר\"ש", "בן", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 6 = ["כי", "נשחטין", "לעבודת", "כוכבים", "מאי", "הוי"]) ∧
    (forbiddenCalf s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 4 = ["והא", "את", "הוא", "דשרי"]) ∧
    (forbiddenCalf true false = true ∧ forbiddenCalf false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhatOfCalvesSlaughteredForIdols
