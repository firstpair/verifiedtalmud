import VerifiedTalmud.Catalog
/-! 83b:4. Shmuel accepts Rabbi Yosei here; what did Rav say? The first flag says Shmuel’s agreement is known, the second that the case is protracted labor. It stands unresolved: Rav stated nothing, and his view could not be inferred. The first flag says Rav stated a view, the second that it could be inferred. -/
namespace Talmud.ProtractedLaborUnresolved
open Catalog

def words : List String := ["קושי", "מה", "לי", "אמר", "רב", "תיקו"]

abbrev knownView (ravStated inferable : Bool) : Bool := ravStated || inferable
abbrev asked (shmuelAgreed protractedLabor : Bool) : Bool := shmuelAgreed && protractedLabor

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 4 = ["מה", "לי", "אמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["קושי", "מה", "לי", "אמר", "רב"]) ∧
    (asked true true = true ∧ asked s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 1 = ["תיקו"]) ∧
    (knownView false false = false ∧ knownView true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ProtractedLaborUnresolved
