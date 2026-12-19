import VerifiedTalmud.Catalog
/-! 87a:8–11. Bad encounter. The flag says whether freed; pay. -/
namespace Talmud.DeafMinorInjuryBad
open Catalog

def paragraph8 : List String := ["חש\"ו", "פגיעתן", "רעה", "החובל", "בהן", "חייב", "והם", "שחבלו", "באחרים", "פטורין"]
def paragraph9 : List String := ["העבד", "והאשה", "פגיעתן", "רעה", "החובל", "בהם", "חייב", "והם", "שחבלו", "באחרים", "פטורין", "אבל", "משלמין", "לאחר", "זמן", "נתגרשה", "האשה", "נשתחרר", "העבד", "חייבין", "לשלם"]
def paragraph10 : List String := ["המכה", "אביו", "ואמו", "ועשה", "בהן", "חבורה", "והחובל", "בחבירו", "בשבת", "פטור", "מכולן", "מפני", "שהוא", "נדון", "בנפשו"]
def paragraph11 : List String := ["והחובל", "בעבד", "כנעני", "שלו", "פטור", "מכולן:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev payLater5041 (freed : Bool) : Bool := freed

theorem textualCase  :
    ((words.drop 0).take 3 = ["חש\"ו", "פגיעתן", "רעה"]) ∧
    (payLater5041 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["נתגרשה", "האשה", "נשתחרר", "העבד", "חייבין", "לשלם"]) ∧
    (payLater5041 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafMinorInjuryBad
