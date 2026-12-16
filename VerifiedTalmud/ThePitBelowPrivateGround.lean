import VerifiedTalmud.Catalog
/-! 34b:1. The private column extends downward just as it extends upward. The model tests membership by this argument alone. A pit situated in public ground lacks the private column premise. Its own legal status remains to be examined. -/
namespace Talmud.ThePitBelowPrivateGround
open Catalog

def words : List String := ["פשיטא", "רה\"י", "עולה", "עד", "לרקיע", "וכי", "היכי", "דסלקא", "לעיל", "ה\"נ", "דנחתא", "לתחת", "ואלא", "דקאי", "ברשות", "הרבים"]

abbrev within584 (privateGround : Bool) (_depth : Nat) := privateGround

theorem textualCase (n : Nat) :
    ((words.drop 0).take 12 = ["פשיטא", "רה\"י", "עולה", "עד", "לרקיע", "וכי", "היכי", "דסלקא", "לעיל", "ה\"נ", "דנחתא", "לתחת"]) ∧
    (within584 true (11+n) = within584 true 0) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 12).take 4 = ["ואלא", "דקאי", "ברשות", "הרבים"]) ∧
    (within584 false n ≠ within584 true n) := by
  refine ⟨by decide, ?_⟩
  simp [within584]

end Talmud.ThePitBelowPrivateGround
