import VerifiedTalmud.Catalog
/-! 50b:6. Restrict the comparison to uses covered by this statement and group nonfood uses into one class. Model the comparison to Rabbi Eliezer’s wine ruling as applying the same test to each item. -/
namespace Talmud.BreadAndTheUseOfWine
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דאמר", "שמואל", "עושה", "אדם", "כל", "צרכיו", "בפת", "כמאן", "כר'", "אליעזר"]

inductive Use where | food | other deriving DecidableEq
abbrev permitted (broad : Bool) (purpose : Use) := purpose = .food ∨ broad = true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["כר'", "אליעזר"]) else
  false

theorem textualCase (u : Use) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 5 = ["עושה", "אדם", "כל", "צרכיו", "בפת"]) ∧
    ((permitted true u ∧ ¬ permitted false u) ↔ u = .other) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 3 = ["כמאן", "כר'", "אליעזר"]) ∧
    ((permitted b .other ∧ permitted b .food) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BreadAndTheUseOfWine
