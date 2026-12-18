import VerifiedTalmud.Catalog
/-! 105b:11. Use equal units for the field estimate and Rabban Shimon ben Gamliel’s measure of falling grain. Neither amount is fixed here. Express a conditional comparison without ranking the two measures in general. -/
namespace Talmud.WindScatteredGleanings
open Catalog

def words : List String := ["תנן", "התם", "הרוח", "שפיזרה", "את", "העומרין", "אומדים", "אותה", "כמה", "לקט", "ראויה", "לעשות", "ונותן", "לעניים", "רשב\"ג", "אומר", "נותן", "לעניים", "כדי", "נפילה"]

abbrev distribution1262 (useDrop : Bool) (estimate dropMeasure : Nat) := if useDrop then dropMeasure else estimate

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (a d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 12 = ["הרוח", "שפיזרה", "את", "העומרין", "אומדים", "אותה", "כמה", "לקט", "ראויה", "לעשות", "ונותן", "לעניים"] ∧
     (words.drop 14).take 6 = ["רשב\"ג", "אומר", "נותן", "לעניים", "כדי", "נפילה"]) ∧
    (distribution1262 true a d = distribution1262 false a d ↔ a = d) := by
  refine ⟨by decide, ?_⟩
  simp [distribution1262] <;> omega

theorem consequence (a d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 6 = ["רשב\"ג", "אומר", "נותן", "לעניים", "כדי", "נפילה"]) ∧
    (a ≤ d → distribution1262 true a d = distribution1262 false a d + (d-a)) := by
  refine ⟨by decide, ?_⟩
  simp [distribution1262] <;> omega

end Talmud.WindScatteredGleanings
