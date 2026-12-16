import VerifiedTalmud.Catalog
/-! 19a:8. The aligned question names Rabbi Shimon ben Yehuda, reporting Rabbi Shimon in the preceding clause. One of two paths is impure. Walking both without purification ensures exposure whichever path is impure. Rava on 19b posits that the first walk was forgotten. Apply the same certainty test to the remembered walks. Remembering the second alone leaves only partial knowledge. -/
namespace Talmud.AllCasesAndTheTwoPaths
open Catalog

def words : List String := ["בכולן"]

abbrev exposure892 (firstImpure walkedFirst walkedSecond : Bool) := (firstImpure && walkedFirst) || (!firstImpure && walkedSecond)
abbrev certain892 (first second : Bool) := exposure892 true first second && exposure892 false first second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 0).take 1 = ["בכולן"]) else
  false

theorem textualCase (firstImpure : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 0).take 1 = ["בכולן"]) ∧
    (exposure892 firstImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases firstImpure <;> decide

theorem consequence (recallFirst : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 0).take 1 = ["בכולן"]) ∧
    (certain892 true true = true ∧ (certain892 recallFirst true = true ↔ recallFirst = true)) := by
  refine ⟨by decide, ?_⟩
  cases recallFirst <;> decide

end Talmud.AllCasesAndTheTwoPaths
