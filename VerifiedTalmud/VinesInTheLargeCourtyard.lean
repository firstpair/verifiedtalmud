import VerifiedTalmud.Catalog
/-! 92a:13. The flag says whether vines are in the large one. The seeds are forbidden. -/
namespace Talmud.VinesInTheLargeCourtyard
open Catalog

def words : List String := ["כיצד", "גפנים", "בגדולה", "אסור", "לזרוע", "את", "הקטנה", "ואם", "זרע", "זרעין", "אסורין"]

abbrev forbidden2952 (vinesInLarge : Bool) : Bool := vinesInLarge

theorem textualCase  :
    ((words.drop 0).take 7 = ["כיצד", "גפנים", "בגדולה", "אסור", "לזרוע", "את", "הקטנה"]) ∧
    (forbidden2952 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ואם", "זרע", "זרעין", "אסורין"]) ∧
    (forbidden2952 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VinesInTheLargeCourtyard
