import VerifiedTalmud.Catalog
/-! 28b:4–5. The flags mark that goat meat is better and that the daily offering is taken from the best. If both held, the daily offering would be a goat; it is a lamb. King Yannai ordered his right hand cut for gesturing; the left was cut after a bribe, and the king then ordered the right cut as well. One and one make both hands. -/
namespace Talmud.YannaiAndTheHandsOfIssachar
open Catalog

def paragraph4 : List String := ["מאי", "סליקא", "ליה", "ינאי", "מלכא", "ומלכתא", "הוו", "יתבין", "מלכא", "אמר", "גדיא", "יאי", "ומלכתא", "אמרה", "אימרא", "יאי", "אמרו", "נשייליה", "ליששכר", "איש", "כפר", "ברקאי", "דכהן", "גדול", "הוא", "וקים", "ליה", "קדירה"]
def paragraph5 : List String := ["שיילוהו", "א\"ל", "אי", "גדיא", "יאי", "ייסק", "לתמידא", "בהדי", "דאמר", "אחוי", "בידיה", "אמר", "להון", "מלכא", "הואיל", "ואחוי", "בידיה", "קוצו", "לידיה", "דימינא", "יהיב", "שוחדא", "קציוה", "לידיה", "שמאלא", "שמע", "מלכא", "אמר", "ליקצו", "נמי", "לידיה", "דימינא", "אמר", "רב", "יוסף", "בריך", "רחמנא", "דשקליה", "ליששכר", "איש", "כפר", "ברקאי", "למטרפסיה"]

def words : List String := paragraph4 ++ paragraph5
abbrev goatWouldBeDaily (goatBetter dailyFromBest : Bool) : Bool := goatBetter && dailyFromBest
abbrev handsCut (right left : Nat) : Nat := right + left

def inPassage (p : Person) : Bool :=
  if p = «yannai» then decide ((words.drop 3).take 1 = ["ינאי"]) else
  if p = «issachar-the-man-of-kfar-barkai» then decide ((words.drop 18).take 4 = ["ליששכר", "איש", "כפר", "ברקאי"]) else
  false

theorem textualCase (g d : Bool) :
    (inPassage «yannai» = true ∧
     inPassage «issachar-the-man-of-kfar-barkai» = true ∧
     (words.drop 30).take 5 = ["אי", "גדיא", "יאי", "ייסק", "לתמידא"]) ∧
    (goatWouldBeDaily g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem consequence (r l : Nat) :
    (inPassage «yannai» = true ∧
     inPassage «issachar-the-man-of-kfar-barkai» = true ∧
     (words.drop 45).take 3 = ["קוצו", "לידיה", "דימינא"]) ∧
    (r = 1 → l = 1 → handsCut r l = 2) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

end Talmud.YannaiAndTheHandsOfIssachar
