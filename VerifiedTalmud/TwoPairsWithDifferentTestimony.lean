import VerifiedTalmud.Catalog
/-! 86b:10. Count the two grammatical forms introducing pairs. The dispute concerns the significance of separate groups. The first group reports taking and the second eating. The words occur on opposite sides of the second group marker. -/
namespace Talmud.TwoPairsWithDifferentTestimony
open Catalog

def words : List String := ["ומחלוקת", "בבן", "סורר", "ומורה", "שנים", "אומרים", "בפנינו", "גנב", "ושנים", "אומרים", "בפנינו", "אכל"]

inductive Evidence64 where | taking | eating deriving DecidableEq
open Evidence64
abbrev count64 (e : Evidence64) := if e = taking then words.count "שנים" else words.count "ושנים"
abbrev allegations64 := (words.idxOf "גנב",words.idxOf "אכל")

theorem textualCase  :
    ((words.drop 4).take 8 = ["שנים", "אומרים", "בפנינו", "גנב", "ושנים", "אומרים", "בפנינו", "אכל"]) ∧
    (count64 taking = 1 ∧ count64 eating = 1 ∧ words.count "בפנינו" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["בפנינו", "גנב", "ושנים", "אומרים", "בפנינו", "אכל"]) ∧
    (allegations64.1 < words.idxOf "ושנים" ∧ words.idxOf "ושנים" < allegations64.2 ∧ allegations64.2 < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPairsWithDifferentTestimony
