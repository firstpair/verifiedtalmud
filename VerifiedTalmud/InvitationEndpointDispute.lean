import VerifiedTalmud.Catalog
/-! 46a:8. Code the point after the call to bless as one and the end of the first blessing as two. Zero means no view is recorded here. The codes follow the order of recitation. -/
namespace Talmud.InvitationEndpointDispute
open Catalog

def words : List String := ["רב", "נחמן", "אמר", "עד", "נברך", "ורב", "ששת", "אמר", "עד", "הזן"]

abbrev endpoint (p : Person) : Nat := if p = «rav-nachman-b-yaakov» then 1 else if p = «rav-sheshet» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 1 = ["ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 5 = ["רב", "נחמן", "אמר", "עד", "נברך"]) ∧
    (endpoint «rav-nachman-b-yaakov» = 1 ∧ endpoint «rav-sheshet» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 5 = ["ורב", "ששת", "אמר", "עד", "הזן"]) ∧
    (endpoint «rav-nachman-b-yaakov» < endpoint «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InvitationEndpointDispute
