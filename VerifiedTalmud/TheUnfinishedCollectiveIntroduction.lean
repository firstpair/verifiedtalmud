import VerifiedTalmud.Catalog
/-! 46a:15. The aligned translation identifies a collective introduction by the Sages. The one-word paragraph supplies no named individual. Count only words after the introduction in this paragraph. Do not attribute the following side’s argument to this citation. -/
namespace Talmud.TheUnfinishedCollectiveIntroduction
open Catalog

def words : List String := ["אמרי"]

abbrev speaker := words.head?
abbrev contentWords := words.drop 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["אמרי"]) ∧
    (speaker = some "אמרי" ∧ words.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["אמרי"]) ∧
    (contentWords = [] ∧ ∀ w, w ∉ contentWords) := by
  refine ⟨by decide, ?_⟩
  simp [contentWords, words]

end Talmud.TheUnfinishedCollectiveIntroduction
