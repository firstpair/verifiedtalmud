import VerifiedTalmud.Catalog
/-! 67a:1–2. Hot bread over an open barrel is forbidden by all, cool bread over a stoppered one permitted by all; they disagree only over the mixed cases. The flags mark the stricter view, hot bread and an open barrel. Anything that benefits from the flavor a forbidden item imparts is forbidden; what is spoiled by it is permitted. The first flag marks benefit, the second imparted flavor. -/
namespace Talmud.HotBreadOverAnOpenBarrel
open Catalog

def paragraph1 : List String := ["דברי", "הכל", "אסורה", "בפת", "צוננת", "וחבית", "מגופה", "דברי", "הכל", "מותרת", "לא", "נחלקו", "אלא", "בפת", "חמה", "וחבית", "מגופה", "בפת", "צוננת", "וחבית", "פתוחה", "והא", "דידי", "נמי", "כפת", "חמה", "וחבית", "פתוחה", "דמי:"]
def paragraph2 : List String := ["זה", "הכלל", "כל", "שבהנאתו", "בנותן", "טעם", "כו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "הכי", "הלכתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (strict hot opened : Bool) : Bool := (hot && opened) || (strict && (hot || opened))
abbrev forbiddenByFlavor (benefits imparts : Bool) : Bool := benefits && imparts

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 36).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 39).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 7 = ["לא", "נחלקו", "אלא", "בפת", "חמה", "וחבית", "מגופה"]) ∧
    (forbidden false false false = false ∧ forbidden false true true = true ∧ forbidden true true false = true ∧ forbidden false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 6 = ["זה", "הכלל", "כל", "שבהנאתו", "בנותן", "טעם"]) ∧
    (forbiddenByFlavor b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HotBreadOverAnOpenBarrel
