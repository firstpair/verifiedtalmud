import VerifiedTalmud.Catalog
/-! 82a:12. The flag says whether the case is the usual one. Even an optional purpose. -/
namespace Talmud.NotJustTheUsualCase
open Catalog

def words : List String := ["מהו", "דתימא", "אורחא", "דמלתא", "קתני", "קמ\"ל"]

abbrev optionalEiruv3283 (usual : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מהו", "דתימא", "אורחא", "דמלתא", "קתני"]) ∧
    (optionalEiruv3283 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 1 = ["קמ\"ל"]) ∧
    (optionalEiruv3283 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotJustTheUsualCase
