import VerifiedTalmud.Catalog
/-! 126a:12. Record the attribution exactly as this version states it. The rule about viewing the hollow of the impurity is given in Rabbi Yose’s own name. -/
namespace Talmud.YoseExplicitVersion
open Catalog

def words : List String := ["רב", "אחא", "בריה", "דרבא", "מתני", "לה", "בהדיא", "רבי", "יוסי", "אומר", "רואין", "את", "חלל", "הטומאה"]

abbrev taughtInNameOf (p : Person) : Option Person := if p = «rav-aha-b-rava» then some «rabbi-yose-b-chalafta» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 6 = ["מתני", "לה", "בהדיא", "רבי", "יוסי", "אומר"]) ∧
    (taughtInNameOf «rav-aha-b-rava» = some «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 4 = ["רואין", "את", "חלל", "הטומאה"]) ∧
    (taughtInNameOf «rabbi-yose-b-chalafta» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseExplicitVersion
