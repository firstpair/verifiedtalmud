import VerifiedTalmud.Catalog
/-! 75b:4. A single large letter, with capacity measured in ordinary letters. Compare writing with erasing for later writing. -/
namespace Talmud.LargeLetterSpace
open Catalog

def words : List String := ["כתב", "אות", "אחת", "גדולה", "ויש", "במקומה", "לכתוב", "שתים", "פטור", "מחק", "אות", "גדולה", "ויש", "במקומה", "לכתוב", "שתים", "חייב"]

def reaches (p : Person) (erase : Bool) (space : Nat) :=
  p = «rabbi-menahem-b-r-yose» ∧ 2 ≤ (if erase then space else 1)
theorem stricter (n : Nat) :
    (reaches «rabbi-menahem-b-r-yose» true n ∧ ¬ reaches «rabbi-menahem-b-r-yose» false n) ↔ 2 ≤ n := by simp [reaches]
theorem monotone (n k : Nat) (h : reaches «rabbi-menahem-b-r-yose» true n) :
    reaches «rabbi-menahem-b-r-yose» true (n+k) ∧ ¬ reaches «rabbi-menahem-b-r-yose» false (n+k) := by rw [stricter]; simp [reaches] at h; omega
theorem cited : words[8]? = some "פטור" ∧ words[16]? = some "חייב" ∧
    reaches «rabbi-menahem-b-r-yose» true 2 ∧ ¬ reaches «rabbi-menahem-b-r-yose» false 2 := by simp [words,reaches]

end Talmud.LargeLetterSpace
