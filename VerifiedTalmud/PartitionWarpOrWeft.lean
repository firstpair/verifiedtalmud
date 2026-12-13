import VerifiedTalmud.Catalog
/-! 16b:12. Rabbi Yose son of Rabbi Yehuda requires vertical and horizontal elements. The Sages accept either. Exactly one direction present is necessary and sufficient for disagreement. Adding horizontal elements to vertical ones changes the strict test alone. With no vertical elements it changes only the more permissive test. -/
namespace Talmud.PartitionWarpOrWeft
open Catalog

def words : List String := ["כל", "מחיצה", "שאינה", "של", "שתי", "ושל", "ערב", "אינה", "מחיצה", "דברי", "רבי", "יוסי", "בר'", "יהודה", "וחכמים", "אומרים", "אחד", "משני", "דברים:"]

def partition (strict warp weft : Bool) := if strict then warp && weft else warp || weft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 10).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (w h : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 9 = ["כל", "מחיצה", "שאינה", "של", "שתי", "ושל", "ערב", "אינה", "מחיצה"] ∧
     (words.drop 14).take 5 = ["וחכמים", "אומרים", "אחד", "משני", "דברים:"]) ∧
    (partition true w h ≠ partition false w h ↔ w ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

theorem consequence (s w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 4).take 3 = ["שתי", "ושל", "ערב"] ∧
     (words.drop 16).take 3 = ["אחד", "משני", "דברים:"]) ∧
    ((partition s w false ≠ partition s w true) ↔ s = w) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.PartitionWarpOrWeft
