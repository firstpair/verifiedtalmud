import VerifiedTalmud.Catalog
/-! 50a:16. The Hebrew prints a parenthetical Eliezer. The aligned translation reads Elazar. The two catalog entries represent alternative readings, with the usual unqualified identifications provisional. Both name readings introduce the dilemma continued at 50b:1 about the Yom Kippur bull. Keep its individual classification fixed and allow either answer on effectiveness. -/
namespace Talmud.TheVariantAtTheBullQuestion
open Catalog

def words : List String := ["ת\"ש", "דבעי", "ר'", "(אליעזר)"]

abbrev attribution1763 (aligned : Bool) := if aligned then «rabbi-elazar-b-pedat» else «rabbi-eliezer-b-hyrcanus»
abbrev substitution1763 (individual effective : Bool) := individual && effective
def inPassage (p : Person) : Bool := [«rabbi-eliezer-b-hyrcanus»,«rabbi-elazar-b-pedat»].contains p

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["ת\"ש", "דבעי", "ר'", "(אליעזר)"]) ∧
    (attribution1763 false = «rabbi-eliezer-b-hyrcanus» ∧ attribution1763 true = «rabbi-elazar-b-pedat» ∧ attribution1763 false ≠ attribution1763 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 3 = ["דבעי", "ר'", "(אליעזר)"]) ∧
    (substitution1763 i true ≠ substitution1763 i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheVariantAtTheBullQuestion
