import VerifiedTalmud.Catalog
/-! 107a:1–2. Removed. Into the shafts. -/
namespace Talmud.CropAndFeathers
open Catalog

def paragraph1 : List String := ["מוראה", "ונוצה"]
def paragraph2 : List String := ["והאיכא", "נסכים", "לשיתין", "אזלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev libationsAt3750 : Nat := 60

theorem textualCase  :
    ((words.drop 0).take 2 = ["מוראה", "ונוצה"]) ∧
    (libationsAt3750 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["והאיכא", "נסכים", "לשיתין", "אזלי"]) ∧
    (libationsAt3750 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CropAndFeathers
