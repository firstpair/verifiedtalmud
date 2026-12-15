import VerifiedTalmud.Catalog
/-! 70a:2–3. The door crack is the only line of observation in this case. The side barrels lie outside it. Model perceived observation rather than actual return. The second account supplies an independent possibility of being seen. -/
namespace Talmud.TwoLockedDoorsAndPossibleObservation
open Catalog

def paragraph2 : List String := ["ההוא", "ביתא", "דהוה", "יתיב", "ביה", "חמרא", "דישראל", "על", "עובד", "כוכבים", "אחדה", "לדשא", "באפיה", "והוה", "ביזעא", "בדשא", "אישתכח", "עובד", "כוכבים", "דקאי", "ביני", "דני", "אמר", "רבא", "כל", "דלהדי", "ביזעא", "שרי", "דהאי", "גיסא", "והאי", "גיסא", "אסור"]
def paragraph3 : List String := ["ההוא", "חמרא", "דישראל", "דהוה", "יתיב", "בביתא", "דהוה", "דייר", "ישראל", "בעליונה", "ועובד", "כוכבים", "בתחתונה", "שמעו", "קל", "תיגרא", "נפקי", "קדים", "אתא", "עובד", "כוכבים", "אחדה", "לדשא", "באפיה", "אמר", "רבא", "חמרא", "שרי", "מימר", "אמר", "כי", "היכי", "דקדים", "אתאי", "אנא", "קדים", "ואתא", "ישראל", "ויתיב", "בעליונה", "וקא", "חזי", "לי"]

def words : List String := paragraph2 ++ paragraph3
abbrev permitted (visibleFromCrack upstairsPossible : Bool) := visibleFromCrack || upstairsPossible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 11 = ["אמר", "רבא", "כל", "דלהדי", "ביזעא", "שרי", "דהאי", "גיסא", "והאי", "גיסא", "אסור"]) ∧
    (permitted v false = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 57).take 4 = ["אמר", "רבא", "חמרא", "שרי"] ∧
     (words.drop 68).take 8 = ["קדים", "ואתא", "ישראל", "ויתיב", "בעליונה", "וקא", "חזי", "לי"]) ∧
    (permitted v true ≠ permitted v false ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoLockedDoorsAndPossibleObservation
