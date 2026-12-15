import VerifiedTalmud.Catalog
/-! 142b:1. Use increasing times for distinct deaths. Other requirements are left as a parameter. The stated order blocks this route regardless of them. The model makes survival necessary but leaves the rest of the succession conditions open. Reversing the order removes only this obstacle. -/
namespace Talmud.TheBlockedRouteThroughAPredeceasedSon
open Catalog

def words : List String := ["דהוא", "מיית", "ברישא", "ואין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב"]

abbrev through74 (sonDeath motherDeath : Nat) (otherConditions : Bool) := motherDeath < sonDeath ∧ otherConditions = true

theorem textualCase (s m : Nat) (c : Bool) :
    ((words.drop 0).take 9 = ["דהוא", "מיית", "ברישא", "ואין", "הבן", "יורש", "את", "אמו", "בקבר"]) ∧
    (s < m → ¬ through74 s m c) := by
  refine ⟨by decide, ?_⟩
  unfold through74
  intro h hp
  exact (Nat.lt_asymm h) hp.1

theorem consequence  :
    ((words.drop 3).take 10 = ["ואין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב"]) ∧
    (through74 2 1 true ∧ ¬ through74 2 1 false ∧ ¬ through74 1 2 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBlockedRouteThroughAPredeceasedSon
