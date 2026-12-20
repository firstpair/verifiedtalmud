import VerifiedTalmud.Catalog
/-! 10b:5–6, 10b:7–8, 10b:20. Model the objection locally by gaps at least as wide as the enclosed board. At every positive common width the three boards exceed two gaps in total, yet both gaps meet the local test. In half cubits the internal board now measures three between two spaces of two each. The whole arrangement still occupies five cubits. The reply accepts it and mentions the extra work. Encode only the known width and height remedies. With just one feature, interchanging the two questions changes the result in this restricted model. The baraita that follows adds further evidence for a frame at height. -/
namespace Talmud.BoardsBetweenTwoSpaces
open Catalog

def paragraph5 : List String := ["ויעשה", "פס", "אמה", "וירחיק", "אמה", "ויעשה", "פס", "אמה", "וירחיק", "אמה", "ויעשה", "פס", "אמה", "ש\"מ", "עומד", "כפרוץ", "אסור"]
def paragraph6 : List String := ["לעולם", "אימא", "לך", "מותר", "ושאני", "הכא", "דאתא", "אוירא", "דהאי", "גיסא", "ודהאי", "גיסא", "ומבטל", "ליה"]
def paragraph7 : List String := ["וירחיק", "אמה", "ויעשה", "פס", "אמה", "ומחצה", "וירחיק", "אמה", "ויעשה", "פס", "אמה", "ומחצה"]
def paragraph8 : List String := ["אין", "הכי", "נמי", "וכולי", "האי", "לא", "אטרחוה", "רבנן"]
def paragraph20 : List String := ["אם", "יש", "לו", "צורת", "הפתח", "אף", "על", "פי", "שרחב", "מעשר", "אינו", "צריך", "למעט:", "אשכחן", "צורת", "הפתח", "דמהניא", "ברחבו", "ואמלתרא", "דמהניא", "בגבהו"]
def context11ap1 : List String := ["איפכא", "מאי"]
def context11ap2 : List String := ["ת\"ש", "דתניא", "מבוי", "שהוא", "גבוה", "מעשרים", "אמה", "ימעט", "ואם", "יש", "לו", "צורת", "הפתח", "אינו", "צריך", "למעט"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph20

def canceled (l b r : Nat) := l ≥ b ∧ r ≥ b
def repairs (frame cornice : Bool) := (frame,cornice)

theorem localGap (w : Nat) :
    ((words.drop 1).take 12 = ["פס", "אמה", "וירחיק", "אמה", "ויעשה", "פס", "אמה", "וירחיק", "אמה", "ויעשה", "פס", "אמה"] ∧
     (words.drop 23).take 8 = ["דאתא", "אוירא", "דהאי", "גיסא", "ודהאי", "גיסא", "ומבטל", "ליה"]) ∧
    (0 < w → 2*w < 3*w ∧ canceled w w w) := by
  refine ⟨by decide, ?_⟩
  unfold canceled
  omega

theorem largerBoards (b : Nat) :
    ((words.drop 31).take 6 = ["וירחיק", "אמה", "ויעשה", "פס", "אמה", "ומחצה"] ∧
     (words.drop 43).take 8 = ["אין", "הכי", "נמי", "וכולי", "האי", "לא", "אטרחוה", "רבנן"]) ∧
    ((2 + b + 2 + b = 10 ↔ b = 3) ∧ ¬canceled 2 3 2) := by
  refine ⟨by decide, ?_⟩
  unfold canceled
  omega

theorem axes (frame cornice : Bool) :
    ((context11ap1.drop 0).take 2 = ["איפכא", "מאי"] ∧
     (context11ap2.drop 8).take 8 = ["ואם", "יש", "לו", "צורת", "הפתח", "אינו", "צריך", "למעט"] ∧
     (words.drop 65).take 7 = ["צורת", "הפתח", "דמהניא", "ברחבו", "ואמלתרא", "דמהניא", "בגבהו"]) ∧
    (repairs frame cornice ≠ repairs cornice frame ↔ frame ≠ cornice) := by
  refine ⟨by decide, ?_⟩
  cases frame <;> cases cornice <;> decide

end Talmud.BoardsBetweenTwoSpaces
