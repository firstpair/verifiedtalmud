import VerifiedTalmud.Catalog
/-! 38b:4. The flags mark a Jew lighting the oven, baking, or stirring its coals; any one suffices. It is permitted if a Jew came and stirred the coals; with no Jewish part it is not. -/
namespace Talmud.OvenLitOrBakedByAJew
open Catalog

def words : List String := ["אמר", "רבינא", "הלכתא", "הא", "ריפתא", "דשגר", "עובד", "כוכבים", "ואפה", "ישראל", "א\"נ", "שגר", "ישראל", "ואפה", "עובד", "כוכבים", "א\"נ", "שגר", "עובד", "כוכבים", "ואפה", "עובד", "כוכבים", "ואתא", "ישראל", "וחתה", "בה", "חתויי", "שפיר", "דמי"]

abbrev breadPermitted (jewLit jewBaked jewStirred : Bool) : Bool := jewLit || jewBaked || jewStirred

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 5 = ["דשגר", "עובד", "כוכבים", "ואפה", "ישראל"]) ∧
    (breadPermitted false true false = true ∧ breadPermitted true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 7 = ["ואתא", "ישראל", "וחתה", "בה", "חתויי", "שפיר", "דמי"]) ∧
    (breadPermitted false false true = true ∧ breadPermitted false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OvenLitOrBakedByAJew
