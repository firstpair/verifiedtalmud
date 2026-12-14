import VerifiedTalmud.Catalog
/-! 4a:4–5. The first flag marks one who knows which cake the fig was pressed into, the second one who knows where in it. Not knowing the cake is the very case in dispute. He knows the cake but not whether the fig went to its north or south side. -/
namespace Talmud.FigPressedIntoACake
open Catalog

def paragraph4 : List String := ["דרסה", "בעגול", "ואינו", "יודע", "באיזה", "עגול", "דרסה", "דברי", "הכל", "יעלו", "דברי", "הכל", "היינו", "פלוגתייהו"]
def paragraph5 : List String := ["אמר", "רב", "פפא", "הכי", "קאמר", "דרסה", "בעגול", "ואינו", "יודע", "באיזה", "מקום", "עגול", "דרסה", "אי", "לצפונה", "אי", "לדרומה", "דברי", "הכל", "יעלו"]

def words : List String := paragraph4 ++ paragraph5
abbrev allAgreeNullified (knowsWhichCake knowsSpot : Bool) : Bool := knowsWhichCake && !knowsSpot

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 4 = ["אמר", "רב", "פפא", "הכי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 4 = ["דברי", "הכל", "היינו", "פלוגתייהו"]) ∧
    (allAgreeNullified false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 6 = ["ואינו", "יודע", "באיזה", "מקום", "עגול", "דרסה"]) ∧
    (allAgreeNullified true false = true ∧ allAgreeNullified k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FigPressedIntoACake
