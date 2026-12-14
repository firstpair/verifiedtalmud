import VerifiedTalmud.Catalog
/-! 6a:17–18. The first flag says the animal has been slaughtered, the second that hands were laid. Until slaughter the obligation stands, so it is never a commandment left after slaughter; the question concerns only commandments after designation. The flag says “he atoned” is read of the person. He suggests that the baraita speaks of the person’s atonement and not of atonement for the commandment of laying hands. -/
namespace Talmud.LayingHandsBeforeSlaughter
open Catalog

def paragraph17 : List String := ["אמר", "רבא", "עשה", "דסמיכה", "קאמרת", "שאני", "התם", "דכל", "כמה", "דלא", "שחיט", "בעמוד", "וסמוך", "קאי", "אימת", "קא", "הוי", "עשה", "לאחר", "שחיטה", "לאחר", "שחיטה", "לא", "קא", "מיבעיא", "לן"]
def paragraph18 : List String := ["א\"ל", "רב", "הונא", "בר", "יהודה", "לרבא", "אימא", "כיפר", "גברא"]

def words : List String := paragraph17 ++ paragraph18
abbrev stillOwed (slaughtered laid : Bool) : Bool := !slaughtered && !laid
abbrev atonementFor (readAsPerson : Bool) (commandment : String) : String := if readAsPerson then "the man" else commandment

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 26).take 6 = ["א\"ל", "רב", "הונא", "בר", "יהודה", "לרבא"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 7).take 7 = ["דכל", "כמה", "דלא", "שחיט", "בעמוד", "וסמוך", "קאי"]) ∧
    (stillOwed s l = true ↔ s = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 32).take 3 = ["אימא", "כיפר", "גברא"]) ∧
    (atonementFor true "laying hands" = "the man" ∧ atonementFor false "laying hands" = "laying hands") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LayingHandsBeforeSlaughter
