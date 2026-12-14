import VerifiedTalmud.Catalog
/-! 85b:14–15. He is identified here with the amora Shmuel, as is customary. Record the relation stated in the story. Rabbi could not ordain him, and the book of Adam is cited only as what Shmuel had seen. Neither enters the relation. -/
namespace Talmud.ShmuelPhysicianOfRabbi
open Catalog

def paragraph14 : List String := ["שמואל", "ירחינאה", "אסייה", "דרבי", "הוה", "חלש", "רבי", "בעיניה", "א\"ל", "אימלי", "לך", "סמא", "א\"ל", "לא", "יכילנא", "אשטר", "לך", "משטר", "[א\"ל]", "לא", "יכילנא", "הוה", "מותיב", "ליה", "בגובתא", "דסמני", "תותי", "בי", "סדיה", "ואיתסי"]
def paragraph15 : List String := ["הוה", "קא", "מצטער", "רבי", "למסמכיה", "ולא", "הוה", "מסתייעא", "מילתא", "א\"ל", "לא", "לצטער", "מר", "לדידי", "חזי", "לי", "סיפרא", "דאדם", "הראשון", "וכתיב", "ביה", "שמואל", "ירחינאה"]

def words : List String := paragraph14 ++ paragraph15
abbrev physicianOf (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rabi» else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["שמואל", "ירחינאה"]) else
  if p = «rabi» then decide ((words.drop 3).take 1 = ["דרבי"]) else
  if p = «adam» then decide ((words.drop 47).take 1 = ["דאדם"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «adam» = true ∧
     (words.drop 0).take 5 = ["שמואל", "ירחינאה", "אסייה", "דרבי", "הוה"]) ∧
    (physicianOf «shmuel-(amora)» = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «adam» = true ∧
     (words.drop 43).take 10 = ["לדידי", "חזי", "לי", "סיפרא", "דאדם", "הראשון", "וכתיב", "ביה", "שמואל", "ירחינאה"]) ∧
    (physicianOf «rabi» = none ∧ physicianOf «adam» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelPhysicianOfRabbi
