import VerifiedTalmud.Catalog
/-! 47b:1. Abaye answers Rav Pappa from the end of 47a, as specified by the aligned translation. Assume an unpaid priestly portion and contrast a processed pile with grain still on stalks. Compare early removal with the ordinary duty to set aside the priestly portion. This isolates the stage distinction and does not exempt the Levite from other obligations. -/
namespace Talmud.TheLeviAndTheGrainPile
open Catalog

def words : List String := ["(במדבר", "יח,", "כח)", "מכל", "מעשרותיכם", "תרימו", "ומה", "ראית", "האי", "אידגן", "והאי", "לא", "אידגן:"]

abbrev due1510 (firstEarly piled : Bool) := !firstEarly || piled

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 5 = ["האי", "אידגן", "והאי", "לא", "אידגן:"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["מכל", "מעשרותיכם", "תרימו"] ∧
     (words.drop 8).take 5 = ["האי", "אידגן", "והאי", "לא", "אידגן:"]) ∧
    (due1510 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["ומה", "ראית", "האי", "אידגן", "והאי", "לא", "אידגן:"]) ∧
    (due1510 e p ≠ due1510 false p ↔ e = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.TheLeviAndTheGrainPile
