import VerifiedTalmud.Catalog
/-! 59a:1. Parts: 0 root, 1 leaf. A bitter vegetable; not its leaves. -/
namespace Talmud.RootOfTheBitterHerb
open Catalog

def words : List String := ["עיקרא", "דמרירתא"]

abbrev root2505 (part : Nat) : Bool := part == 0

theorem textualCase  :
    ((words.drop 0).take 1 = ["עיקרא"]) ∧
    (root2505 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דמרירתא"]) ∧
    (root2505 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RootOfTheBitterHerb
