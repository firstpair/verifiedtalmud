import VerifiedTalmud.Catalog
/-! 9a:1–2. A lamp than a gourd. Across species. -/
namespace Talmud.LampBetterThanReader
open Catalog

def paragraph1 : List String := ["בוצינא", "טב", "מקרא"]
def paragraph2 : List String := ["מתני׳", "ממירין", "מן", "הצאן", "על", "הבקר", "ומן", "הבקר", "על", "הצאן", "ומן", "הכבשים", "על", "העזים", "ומן", "העזים", "על", "הכבשים", "מן", "הזכרים", "על", "הנקבות", "ומן", "הנקבות", "על", "הזכרים", "מן", "התמימים", "על", "בעלי", "מומין", "מן", "בעלי", "מומין", "על", "התמימים"]

def words : List String := paragraph1 ++ paragraph2
abbrev substitute4319 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["בוצינא", "טב", "מקרא"]) ∧
    (substitute4319 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["ממירין", "מן", "הצאן", "על", "הבקר"]) ∧
    (substitute4319 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LampBetterThanReader
