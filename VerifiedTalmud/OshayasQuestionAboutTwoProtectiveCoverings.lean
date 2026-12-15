import VerifiedTalmud.Catalog
/-! 119a:20. The issue of two protective coverings begins on Chullin 119b:1. Here only the question formula and name appear. Use the next side’s opening dilemma as context. Compare counting and omitting an extra quantity in common units without deciding which coverings qualify. -/
namespace Talmud.OshayasQuestionAboutTwoProtectiveCoverings
open Catalog

def words : List String := ["בעי", "רב", "אושעיא"]

abbrev questioner := «rav-hoshaya»
abbrev meets (food first extra threshold : Nat) := threshold ≤ food + first + extra

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 3 = ["בעי", "רב", "אושעיא"]) ∧
    (questioner = «rav-hoshaya» ∧ words.take 1 = ["בעי"] ∧ words.drop 3 = []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f a b k : Nat) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 1).take 2 = ["רב", "אושעיא"]) ∧
    ((meets f a b k ∧ ¬ meets f a 0 k) ↔ f+a < k ∧ k-(f+a) ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold meets
  omega

end Talmud.OshayasQuestionAboutTwoProtectiveCoverings
