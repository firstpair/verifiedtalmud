import VerifiedTalmud.Catalog
/-! 6a:4–5. Let m be the worth of a dunghill in Mata Meḥasya and p that of a palace in Pumbedita. True records a horn and false a flask. The exposition of Hannah’s prayer links the horn to a lasting kingdom. -/
namespace Talmud.HornAndFlask
open Catalog

def paragraph4 : List String := ["אקילקי", "דמתא", "מחסיא", "ולא", "אפדני", "דפומבדיתא", "טב", "גילדנא", "סריא", "למיכל", "מכותחא", "דרמי", "כיפי"]
def paragraph5 : List String := ["(שמואל", "א", "ב,", "א)", "ותתפלל", "חנה", "ותאמר", "עלץ", "לבי", "בה'", "רמה", "קרני", "רמה", "קרני", "ולא", "רמה", "פכי", "דוד", "ושלמה", "שנמשחו", "בקרן", "נמשכה", "מלכותם", "שאול", "ויהוא", "שנמשחו", "מן", "הפך", "לא", "נמשכה", "מלכותם:"]

def words : List String := paragraph4 ++ paragraph5
abbrev anointedWithHorn (p : Person) : Option Bool := if p = «king-david» then some true else if p = «king-solomon» then some true else if p = «king-saul» then some false else if p = «yehu» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «hannah» then decide ((words.drop 18).take 1 = ["חנה"]) else
  if p = «king-david» then decide ((words.drop 30).take 1 = ["דוד"]) else
  if p = «king-solomon» then decide ((words.drop 31).take 1 = ["ושלמה"]) else
  if p = «king-saul» then decide ((words.drop 36).take 1 = ["שאול"]) else
  if p = «yehu» then decide ((words.drop 37).take 1 = ["ויהוא"]) else
  false

theorem textualCase (m p : Nat) :
    (inPassage «hannah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «yehu» = true ∧
     (words.drop 0).take 6 = ["אקילקי", "דמתא", "מחסיא", "ולא", "אפדני", "דפומבדיתא"]) ∧
    (p < m → max m p = m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «hannah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «yehu» = true ∧
     (words.drop 30).take 4 = ["דוד", "ושלמה", "שנמשחו", "בקרן"] ∧
     (words.drop 36).take 5 = ["שאול", "ויהוא", "שנמשחו", "מן", "הפך"]) ∧
    (anointedWithHorn «king-david» = some true ∧ anointedWithHorn «king-solomon» = some true ∧ anointedWithHorn «king-saul» = some false ∧ anointedWithHorn «yehu» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HornAndFlask
