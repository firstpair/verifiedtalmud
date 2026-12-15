import VerifiedTalmud.Catalog
/-! 111a:7–8. The first flag marks intercourse that is invalid for levirate purposes, the second Rabbi Neḥemya’s view. Intercourse with her would be invalid, and for the Rabbis invalid intercourse does not exempt the rival wife. Rabbi Neḥemya, who holds that invalid intercourse exempts from ḥalitza. -/
namespace Talmud.InvalidIntercourseAndHalitza
open Catalog

def paragraph7 : List String := ["אלא", "אי", "אמרת", "חרשת", "קנויה", "ואינה", "קנויה", "קטנה", "קנויה", "ומשויירת", "כי", "בא", "על", "חרשת", "אמאי", "נותן", "גט", "והותרה", "הויא", "ליה", "ביאה", "פסולה", "וביאה", "פסולה", "לא", "פטרה"]
def paragraph8 : List String := ["הא", "מני", "רבי", "נחמיה", "היא", "דאמר", "ביאה", "פסולה", "פוטרת", "מחליצה"]

def words : List String := paragraph7 ++ paragraph8
abbrev exempts (invalidIntercourse nehemyaView : Bool) : Bool := !invalidIntercourse || nehemyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 28).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 18).take 8 = ["הויא", "ליה", "ביאה", "פסולה", "וביאה", "פסולה", "לא", "פטרה"]) ∧
    (exempts true false = false ∧ exempts false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 31).take 5 = ["דאמר", "ביאה", "פסולה", "פוטרת", "מחליצה"]) ∧
    (exempts true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InvalidIntercourseAndHalitza
