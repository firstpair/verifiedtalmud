import VerifiedTalmud.Catalog
/-! 44b:17. Distinguish the two written names by their final letters. Treat any additional words as the body of the saying. -/
namespace Talmud.TheClosingSpeakerOfZevachimFortyFour
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev speech (s : String) (body : List String) := ["אמר",s] ++ body

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (words = speech "רבא" [] ∧ words ≠ speech "רבה" []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (body : List String) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (speech "רבא" body = words ↔ body = []) := by
  refine ⟨by decide, ?_⟩
  simp [speech, words]

end Talmud.TheClosingSpeakerOfZevachimFortyFour
