import VerifiedTalmud.Catalog
/-! 8b:11. The gift otherwise conveys all assets. Even a small reservation of land defeats emancipation on this reading. On 9a he accepts a specific land reservation but excludes an unspecified fractional reservation that could include the recipient himself. -/
namespace Talmud.ReservingLandInTheGiftDocument
open Catalog

def words : List String := ["דתנן", "הכותב", "כל", "נכסיו", "לעבדו", "יצא", "בן", "חורין", "שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "בן", "חורין", "ר\"ש", "אומר"]

abbrev freed269 (shimon land ambiguous : Bool) := !ambiguous && (shimon || !land)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 15 = ["הכותב", "כל", "נכסיו", "לעבדו", "יצא", "בן", "חורין", "שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "בן", "חורין"]) ∧
    (freed269 false l false = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 2 = ["ר\"ש", "אומר"]) ∧
    (freed269 true true false = true ∧ freed269 true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReservingLandInTheGiftDocument
