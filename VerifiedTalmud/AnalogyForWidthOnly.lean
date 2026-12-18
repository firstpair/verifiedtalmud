import VerifiedTalmud.Catalog
/-! 60a:3. The flag says whether one follows Rabbi Yehuda. Only the width. -/
namespace Talmud.AnalogyForWidthOnly
open Catalog

def words : List String := ["ור'", "יהודה", "כי", "גמיר", "גזירת", "שוה", "ברחבה", "הוא", "דגמיר"]

abbrev appliesToHeight2939 (yehuda : Bool) : Bool := !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ור'", "יהודה", "כי", "גמיר", "גזירת", "שוה"]) ∧
    (appliesToHeight2939 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["ברחבה", "הוא", "דגמיר"]) ∧
    (appliesToHeight2939 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnalogyForWidthOnly
