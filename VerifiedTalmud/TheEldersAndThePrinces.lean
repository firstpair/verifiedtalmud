import VerifiedTalmud.Catalog
/-! 55a:1. Rabbi Ḥanina’s question on Isaiah begins at the end of 54b. Even absent participation, the preceding standard of opportunity to protest permits a distinct charge. Compare silence with objection while keeping the princes’ conduct and the elders’ ability fixed. Only liability for omission is modeled. -/
namespace Talmud.TheEldersAndThePrinces
open Catalog

def words : List String := ["זקנים", "מה", "חטאו", "אלא", "אימא", "על", "זקנים", "שלא", "מיחו", "בשרים"]

abbrev omission845 (wrong able protest : Bool) := wrong && able && !protest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["זקנים", "מה", "חטאו"]) else
  false

theorem textualCase (able : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 3 = ["זקנים", "מה", "חטאו"]) ∧
    (omission845 true able false = true ↔ able = true) := by
  refine ⟨by decide, ?_⟩
  cases able <;> decide

theorem consequence (wrong able : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 5).take 5 = ["על", "זקנים", "שלא", "מיחו", "בשרים"]) ∧
    (omission845 wrong able false ≠ omission845 wrong able true ↔ wrong = true ∧ able = true) := by
  refine ⟨by decide, ?_⟩
  cases wrong <;> cases able <;> decide

end Talmud.TheEldersAndThePrinces
