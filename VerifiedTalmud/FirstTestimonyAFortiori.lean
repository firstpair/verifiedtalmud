import VerifiedTalmud.Catalog
/-! 31a:20. The flag says whether the testimony is about defilement. “And just as if…” -/
namespace Talmud.FirstTestimonyAFortiori
open Catalog

def words : List String := ["קל", "וחומר", "לעדות", "הראשונה", "מעתה", "ומה", "אם"]

abbrev oneWitness3036 (defilement : Bool) : Bool := defilement

theorem textualCase  :
    ((words.drop 0).take 5 = ["קל", "וחומר", "לעדות", "הראשונה", "מעתה"]) ∧
    (oneWitness3036 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["ומה", "אם"]) ∧
    (oneWitness3036 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstTestimonyAFortiori
