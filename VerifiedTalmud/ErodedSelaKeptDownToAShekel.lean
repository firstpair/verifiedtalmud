import VerifiedTalmud.Catalog
/-! 52b:1–2. The inputs are the face value, the value of the metal, and whether the coin has eroded beyond the stated limit. Beyond it he sells the coin at its worth, not its face value; the numbers 4 and 3 are illustrative. A sela is four dinars and a shekel two, so the baraita lets one keep a sela down to half its value; the input is the value left, in dinars. -/
namespace Talmud.ErodedSelaKeptDownToAShekel
open Catalog

def paragraph1 : List String := ["יתר", "על", "כן", "מוכרה", "בשויה", "מאי", "לאו", "שפחתה", "יותר", "מכדי", "אונאתה", "לא", "יתירה", "דאכתי", "לא", "פחתה", "בכדי", "אונאתה", "מוכרה", "בשויה"]
def paragraph2 : List String := ["מיתיבי", "עד", "כמה", "תיפחת", "ויהא", "רשאי", "לקיימה", "בסלע", "עד", "שקל", "מאי", "לאו", "דפחית", "פורתא", "פורתא", "לא", "דנפיל", "לנורא", "ואפחות", "בחדא", "זימנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev saleValue (face metal : Nat) (erodedBeyond : Bool) : Nat := if erodedBeyond then metal else face
abbrev mayMaintain (remainingDinars : Nat) : Bool := decide (2 ≤ remainingDinars)

theorem textualCase  :
    ((words.drop 0).take 5 = ["יתר", "על", "כן", "מוכרה", "בשויה"]) ∧
    (saleValue 4 3 true = 3 ∧ saleValue 4 3 false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["לקיימה", "בסלע", "עד", "שקל"]) ∧
    (mayMaintain 2 = true ∧ mayMaintain 1 = false ∧ mayMaintain 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErodedSelaKeptDownToAShekel
