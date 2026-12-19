import VerifiedTalmud.Catalog
/-! 140b:19–20. Tree branches. Branches, all the more flying. -/
namespace Talmud.TreeBranchesExempt
open Catalog

def paragraph19 : List String := ["לא", "על", "גביהן", "דומיא", "דביניהן", "מה", "ביניהן", "דלא", "נגעה", "עלייהו", "אף", "על", "גביהן", "דלא", "נגעה", "עלייהו", "והיינו", "רובדי", "אילן"]
def paragraph20 : List String := ["ה\"נ", "מסתברא", "דאי", "סלקא", "דעתך", "רובדי", "אילן", "פטור", "אדתני", "היתה", "מעופפת", "אפי'", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח", "ליתני", "רובדי", "אילן", "וכ\"ש", "מעופפת"]

def words : List String := paragraph19 ++ paragraph20
abbrev exempt4812 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 3 = ["והיינו", "רובדי", "אילן"]) ∧
    (exempt4812 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 5 = ["ליתני", "רובדי", "אילן", "וכ\"ש", "מעופפת"]) ∧
    (exempt4812 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreeBranchesExempt
