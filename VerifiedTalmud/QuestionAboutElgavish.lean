import VerifiedTalmud.Catalog
/-! 54b:2. The two-word heading names the hailstones of Elgavish. The question repeats the complete expression after what. Its explanation follows separately. -/
namespace Talmud.QuestionAboutElgavish
open Catalog

def words : List String := ["אבני", "אלגביש", "מאי", "אבני", "אלגביש"]

abbrev lemma555 := words.take 2
abbrev inquiry555 := words.drop 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["אבני", "אלגביש"]) ∧
    (lemma555 = ["אבני", "אלגביש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מאי", "אבני", "אלגביש"]) ∧
    (inquiry555 = "מאי" :: lemma555) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuestionAboutElgavish
