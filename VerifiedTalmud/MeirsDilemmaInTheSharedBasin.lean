import VerifiedTalmud.Catalog
import VerifiedTalmud.MeirAndYoseOnTheDoubleDoubt
/-! 59b:7. Compare the narrower possibility in 59b:8 with the reading attributed to Reish Lakish in the following discussion. Only the standing case separates these models of shared uncertainty. When the doubt as to which person supplied the blood is absent, the two readings agree for either posture. -/
namespace Talmud.MeirsDilemmaInTheSharedBasin
open Catalog

def words : List String := ["איש", "ואשה", "[כו']", "איבעיא", "להו", "איש", "ואשה", "עומדין", "מה", "לי", "א\"ר", "מאיר"]

abbrev narrow1385 (standing shared : Bool) := standing && !shared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 5 = ["איש", "ואשה", "עומדין", "מה", "לי"]) ∧
    (narrow1385 s true ≠ Talmud.MeirAndYoseOnTheDoubleDoubt.impureFor true s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 2 = ["א\"ר", "מאיר"]) ∧
    (narrow1385 s false = Talmud.MeirAndYoseOnTheDoubleDoubt.impureFor true s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MeirsDilemmaInTheSharedBasin
