import VerifiedTalmud.Catalog
/-! 64b:1. The flag says whether they looked. Nakedness. -/
namespace Talmud.NourishedTheirEyes
open Catalog

def words : List String := ["שזנו", "עיניהם", "מן", "הערווה"]

abbrev atone2973 (looked : Bool) : Bool := looked

theorem textualCase  :
    ((words.drop 0).take 2 = ["שזנו", "עיניהם"]) ∧
    (atone2973 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["מן", "הערווה"]) ∧
    (atone2973 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NourishedTheirEyes
