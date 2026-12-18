import VerifiedTalmud.Catalog
/-! 42a:5. Rav names the school. Its reading requires a prohibition whenever the introduction applies. Model only that implication. Both forms of introduction remain possible once a prohibition is given. -/
namespace Talmud.TheSchoolOfRavReadsLeimor
open Catalog

def words : List String := ["בי", "רב", "אמרי", "לאמר", "לאו", "אמור:"]

abbrev reading1373 (intro prohibition : Bool) := !intro || prohibition

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["בי", "רב", "אמרי", "לאמר", "לאו", "אמור:"]) ∧
    (reading1373 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 3).take 3 = ["לאמר", "לאו", "אמור:"]) ∧
    (reading1373 false true = true ∧ reading1373 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSchoolOfRavReadsLeimor
