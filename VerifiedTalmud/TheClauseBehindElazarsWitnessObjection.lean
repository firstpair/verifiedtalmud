import VerifiedTalmud.Catalog
/-! 86b:5. The aligned explanation supplies two signatures for the middle clause. Model only the premise that a pair is already present. The final clause has a single signature. This explains why moving the handwriting discussion there defeats this objection. -/
namespace Talmud.TheClauseBehindElazarsWitnessObjection
open Catalog

def words : List String := ["וכן", "אמר", "ר'", "יוחנן", "(כתב", "ידו", "שנינו)", "אמר", "ליה", "רבי", "אלעזר", "הרי", "יש", "עליו", "עדים", "אמר", "ליה", "אסיפא"]

abbrev witnesses (lastClause : Bool) := if lastClause then 1 else 2
abbrev objection (lastClause : Bool) := 2 ≤ witnesses lastClause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 4 = ["הרי", "יש", "עליו", "עדים"]) ∧
    (objection false ∧ witnesses false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 3 = ["אמר", "ליה", "אסיפא"]) ∧
    ((¬ objection c) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheClauseBehindElazarsWitnessObjection
