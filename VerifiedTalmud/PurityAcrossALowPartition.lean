import VerifiedTalmud.Catalog
/-! 70b:6–8. The flags mark a partition the other party can reach over and the view of Rabbi Yoḥanan. Rav holds the pure items impure; Rabbi Yoḥanan holds them pure. The flags mark produce within reach of the am ha’aretz and his being caught as a thief if he touches it. In the inner courtyard he has no business, so he fears being taken for a thief and the produce is safe; across a low partition he has no such fear. -/
namespace Talmud.PurityAcrossALowPartition
open Catalog

def paragraph6 : List String := ["למימרא", "דטהרות", "אלימי", "מיין", "נסך", "אין", "דאיתמר", "חצר", "שחלקה", "במסיפס", "אמר", "רב", "טהרותיו", "טמאות", "ובעובד", "כוכבים", "אינו", "עושה", "יין", "נסך", "ורבי", "יוחנן", "אמר", "אף", "טהרותיו", "טהורות"]
def paragraph7 : List String := ["מיתיבי", "הפנימית", "של", "חבר", "והחיצונה", "של", "ע\"ה", "אותו", "חבר", "שוטח", "שם", "פירות", "ומניח", "שם", "כלים", "ואע\"פ", "שידו", "של", "עם", "הארץ", "מגעת", "לשם", "קשיא", "לרב"]
def paragraph8 : List String := ["אמר", "לך", "רב", "שאני", "התם", "שנתפס", "עליו", "כגנב"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev pure (lowPartition followsYochanan : Bool) : Bool := !lowPartition || followsYochanan
abbrev safe (reachable caughtAsThief : Bool) : Bool := !reachable || caughtAsThief

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["אמר", "רב", "טהרותיו", "טמאות"]) ∧
    (pure true y = y ∧ pure false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 3 = ["שנתפס", "עליו", "כגנב"]) ∧
    (safe true false = false ∧ safe r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PurityAcrossALowPartition
