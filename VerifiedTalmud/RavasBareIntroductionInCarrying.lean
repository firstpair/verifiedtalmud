import VerifiedTalmud.Catalog
/-! 76a:9. Test the exact written speaker, preserving the distinction between רבא and רבה. The introductory verb and name exhaust this paragraph. The reported ruling follows separately. -/
namespace Talmud.RavasBareIntroductionInCarrying
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev introduces (speaker : String) := decide (words.take 2 = ["אמר",speaker])

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (introduces "רבא" = true ∧ introduces "רבה" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : String) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (introduces s = true ↔ s = "רבא") := by
  refine ⟨by decide, ?_⟩
  simp [introduces, words, eq_comm]

end Talmud.RavasBareIntroductionInCarrying
