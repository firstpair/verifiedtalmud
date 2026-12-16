import VerifiedTalmud.Catalog
/-! 7a:1. Rav Pappa begins on 6b after Rava proposes changing the closing. The ordered pair of phrases includes the proposed wording and the earlier wording. Treat the two formulae as distinct expressions. No single expression contains both in this list model. -/
namespace Talmud.BothClosingsForTheRainBlessing
open Catalog

def words : List String := ["נימרינהו", "לתרוייהו", "אל", "ההודאות", "ורוב", "ההודאות"]

inductive Closing923 where | godOf | abundant deriving DecidableEq
open Closing923
abbrev both923 (xs : List Closing923) := godOf ∈ xs ∧ abundant ∈ xs

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["נימרינהו", "לתרוייהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["נימרינהו", "לתרוייהו", "אל", "ההודאות", "ורוב", "ההודאות"]) ∧
    (both923 [godOf,abundant]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Closing923) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 4 = ["אל", "ההודאות", "ורוב", "ההודאות"]) ∧
    (¬ both923 [x]) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BothClosingsForTheRainBlessing
