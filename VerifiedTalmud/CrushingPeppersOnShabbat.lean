import VerifiedTalmud.Catalog
/-! 141a:7. The first flag marks crushing several at once, the second Rava’s view. One at a time with the handle of a knife is permitted, two at once are forbidden. Since he crushes them in an unusual way, even many at once are permitted. -/
namespace Talmud.CrushingPeppersOnShabbat
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "הני", "פלפלי", "מידק", "חדא", "חדא", "בקתא", "דסכינא", "שרי", "תרתי", "אסיר", "רבא", "אמר", "כיון", "דמשני", "אפילו", "טובא", "נמי"]

abbrev mayCrush (several followsRava : Bool) := !several || followsRava

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 13).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 10 = ["הני", "פלפלי", "מידק", "חדא", "חדא", "בקתא", "דסכינא", "שרי", "תרתי", "אסיר"]) ∧
    (mayCrush false r = true ∧ mayCrush true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 5 = ["כיון", "דמשני", "אפילו", "טובא", "נמי"]) ∧
    (mayCrush s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CrushingPeppersOnShabbat
