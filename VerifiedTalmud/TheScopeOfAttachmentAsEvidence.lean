import VerifiedTalmud.Catalog
/-! 79b:14. Reish Lakish’s statement continues on 80a. In the ordinary case there, a child’s attachment to the woman suffices for the teruma determination. Reish Lakish does not accept attachment alone as proof for priestly marriage. The two-wife case immediately preceding the speaker tag is separate. -/
namespace Talmud.TheScopeOfAttachmentAsEvidence
open Catalog

def words : List String := ["אמר", "ריש", "לקיש"]

abbrev sufficient681 (attached lineage : Bool) := attached && !lineage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) ∧
    (sufficient681 a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) ∧
    (sufficient681 a false ≠ sufficient681 a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheScopeOfAttachmentAsEvidence
