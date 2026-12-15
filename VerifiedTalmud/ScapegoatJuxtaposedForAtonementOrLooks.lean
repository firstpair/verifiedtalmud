import VerifiedTalmud.Catalog
/-! 13b:9–10. The two goats are juxtaposed; the inner goat is “for the people” and does not atone for priests, so neither does the scapegoat. Plain Rabbi Shimon in this tannaitic dispute is taken as Rabbi Shimon bar Yoḥai. The flags mark priests and a juxtaposition that extends to atonement. Only that the goats be alike in appearance, height and value, three features; it says nothing about atonement, so for him the scapegoat atones for priests. -/
namespace Talmud.ScapegoatJuxtaposedForAtonementOrLooks
open Catalog

def paragraph9 : List String := ["מאי", "טעמיה", "דרבי", "שמעון", "דכתיב", "(ויקרא", "טז,", "ז)", "ולקח", "את", "שני", "השעירים", "איתקש", "שעיר", "המשתלח", "לשעיר", "הנעשה", "בפנים", "מה", "שעיר", "הנעשה", "בפנים", "אינו", "מכפר", "על", "הכהנים", "על", "טומאת", "מקדש", "וקדשיו", "דכתיב", "ביה", "אשר", "לעם", "אף", "שעיר", "המשתלח", "אינו", "מכפר", "על", "הכהנים", "בשאר", "עבירות"]
def paragraph10 : List String := ["ורבי", "יהודה", "אמר", "לך", "להכי", "איתקוש", "שיהו", "שוים", "במראה", "ובקומה", "ובדמים", "הוא", "דאתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev atonesForPriests (forPriests juxtaposedForAtonement : Bool) : Bool := !(forPriests && juxtaposedForAtonement)
abbrev likeness : List String := ["appearance", "height", "value"]

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["דרבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["איתקש", "שעיר", "המשתלח", "לשעיר", "הנעשה", "בפנים"]) ∧
    (atonesForPriests true true = false ∧ atonesForPriests false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 5 = ["שיהו", "שוים", "במראה", "ובקומה", "ובדמים"]) ∧
    (likeness.length = 3 ∧ atonesForPriests true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScapegoatJuxtaposedForAtonementOrLooks
