import VerifiedTalmud.Catalog
/-! 119b:3. The flag says whether she knows if the rival is pregnant. The Gemara asks. -/
namespace Talmud.WaitingIndefinitely
open Catalog

def words : List String := ["לא", "תנשא", "ולא", "תתייבם", "וכו':", "ולעולם"]

abbrev mayMarry2936 (knowsPregnancy : Bool) : Bool := knowsPregnancy

theorem textualCase  :
    ((words.drop 0).take 4 = ["לא", "תנשא", "ולא", "תתייבם"]) ∧
    (mayMarry2936 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["וכו':", "ולעולם"]) ∧
    (mayMarry2936 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitingIndefinitely
