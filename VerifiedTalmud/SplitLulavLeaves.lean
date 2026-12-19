import VerifiedTalmud.Catalog
/-! 32a:5. The flag says whether it is like a broom. Merely spread. -/
namespace Talmud.SplitLulavLeaves
open Catalog

def words : List String := ["נפרצו", "עליו", "כו'", "אמר", "רב", "פפא", "נפרצו", "דעביד", "כי", "חופיא", "נפרדו", "דאיפרוד", "אפרודי"]

abbrev fit3525 (likeBroom : Bool) : Bool := !likeBroom

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 7 = ["אמר", "רב", "פפא", "נפרצו", "דעביד", "כי", "חופיא"]) ∧
    (fit3525 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 3 = ["נפרדו", "דאיפרוד", "אפרודי"]) ∧
    (fit3525 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SplitLulavLeaves
