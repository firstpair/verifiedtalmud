import VerifiedTalmud.Catalog
/-! 8b:1–3. He forbids carrying there. The first flag says the breaches face each other, the second that Rabba’s view is followed. Rav’s case is breaches not opposite; the Tosefta alone might be limited to throwing, so Rav teaches that carrying too is permitted there. -/
namespace Talmud.BreachesOppositeEachOther
open Catalog

def paragraph1 : List String := ["אבל", "זה", "כנגד", "זה", "אימא", "לא"]
def paragraph2 : List String := ["ולרבה", "דאמר", "זה", "כנגד", "זה", "אסור", "הא", "דרב", "במאי", "מוקי", "לה", "בזה", "שלא", "כנגד", "זה", "תרתי", "למה", "לי"]
def paragraph3 : List String := ["אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "לזרוק", "אבל", "לטלטל", "אימא", "לא", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayCarry (oppositeBreaches rabbaView : Bool) : Bool := !(oppositeBreaches && rabbaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 2 = ["ולרבה", "דאמר"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["הא", "דרב", "במאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["ולרבה", "דאמר", "זה", "כנגד", "זה", "אסור"]) ∧
    (mayCarry true true = false ∧ mayCarry false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 7 = ["הני", "מילי", "לזרוק", "אבל", "לטלטל", "אימא", "לא"]) ∧
    (mayCarry false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BreachesOppositeEachOther
