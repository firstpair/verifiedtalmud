import VerifiedTalmud.Catalog
/-! 9b:17. Rabbi’s counterfactual retains the betrothal rule alone. The labels follow the two legal inferences in the aligned discussion. The additional inference excludes this mode of acquisition for a Hebrew maidservant. It leaves the first inference in place. -/
namespace Talmud.RabbiReadsTheObjectSuffix
open Catalog

def words : List String := ["ורבי", "האי", "סברא", "מנא", "ליה", "א\"כ", "לכתוב", "רחמנא", "ובעל", "מאי", "ובעלה", "שמע", "מינה", "תרתי"]

inductive Lesson where | betrothal | exclusion deriving DecidableEq
abbrev lessons (suffixPresent : Bool) := if suffixPresent then [Lesson.betrothal,.exclusion] else [.betrothal]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 3 = ["לכתוב", "רחמנא", "ובעל"]) ∧
    (lessons false = [.betrothal]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 5 = ["מאי", "ובעלה", "שמע", "מינה", "תרתי"]) ∧
    (lessons true = lessons false ++ [.exclusion] ∧ (lessons true).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiReadsTheObjectSuffix
