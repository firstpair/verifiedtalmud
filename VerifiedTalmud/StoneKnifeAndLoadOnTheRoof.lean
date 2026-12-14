import VerifiedTalmud.Catalog
/-! 6a:2–4. Objects left on a roof that fell in an ordinary wind and caused damage. The flags record that another force is involved and that the object is the owner’s property. Fire is distinguished by another force mixed in with it; without such a force the comparison fails. -/
namespace Talmud.StoneKnifeAndLoadOnTheRoof
open Catalog

def paragraph2 : List String := ["הצד", "השוה", "שבהן", "לאתויי", "מאי", "אמר", "אביי", "לאתויי", "אבנו", "סכינו", "ומשאו", "שהניחן", "בראש", "גגו", "ונפלו", "ברוח", "מצויה", "והזיקו"]
def paragraph3 : List String := ["היכי", "דמי", "אי", "בהדי", "דקא", "אזלי", "קא", "מזקי", "היינו", "אש"]
def paragraph4 : List String := ["מאי", "שנא", "אש", "דכח", "אחר", "מעורב", "בו", "וממונך", "ושמירתו", "עליך", "הני", "נמי", "כח", "אחר", "מעורב", "בהן", "וממונך", "ושמירתו", "עליך"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev likeFire (otherForce yourProperty : Bool) := otherForce && yourProperty

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 3 = ["אמר", "אביי", "לאתויי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 7 = ["שהניחן", "בראש", "גגו", "ונפלו", "ברוח", "מצויה", "והזיקו"]) ∧
    (likeFire true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 4 = ["דכח", "אחר", "מעורב", "בו"]) ∧
    (likeFire false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.StoneKnifeAndLoadOnTheRoof
