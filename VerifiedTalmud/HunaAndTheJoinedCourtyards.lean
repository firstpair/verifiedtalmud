import VerifiedTalmud.Catalog
/-! 20a:6. The objection presumes that the two courtyards remain separate. The model tracks that premise alone. The courtyards later joined. In the aligned explanation the dividing wall was breached, removing the premise of two separate courtyards. -/
namespace Talmud.HunaAndTheJoinedCourtyards
open Catalog

def words : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "הונא", "אמר", "לך", "רב", "הונא", "התם", "דהדרן", "וערבן"]

abbrev apparentConflict (separateAtFirst laterJoined : Bool) := separateAtFirst && !laterJoined

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["לימא", "תיהוי", "תיובתא", "דרב", "הונא"]) ∧
    (apparentConflict true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (initial : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 3 = ["התם", "דהדרן", "וערבן"]) ∧
    (apparentConflict initial true = false) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> decide

end Talmud.HunaAndTheJoinedCourtyards
