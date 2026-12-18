import VerifiedTalmud.Catalog
/-! 60b:4. Count mistaken designations. Only one by mistake. -/
namespace Talmud.MistakeIsUnique
open Catalog

def words : List String := ["והתניא", "מה", "הוא", "מיוחד", "אף", "טעותו", "מיוחדת"]

abbrev sanctified2951 (mistakes : Nat) : Nat := min mistakes 1

theorem textualCase  :
    ((words.drop 0).take 4 = ["והתניא", "מה", "הוא", "מיוחד"]) ∧
    (sanctified2951 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אף", "טעותו", "מיוחדת"]) ∧
    (sanctified2951 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MistakeIsUnique
