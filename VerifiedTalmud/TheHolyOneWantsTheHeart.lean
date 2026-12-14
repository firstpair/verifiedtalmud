import VerifiedTalmud.Catalog
/-! 106b:13–14. Rav Yehuda found the mishna on pickled olives as hard as the debates of Rav and Shmuel, yet his devotion surpassed theirs. With the heart flag first, one unit of learning against thirteen still wins. The Holy One seeks the heart: without it, no amount of learning prevails over one who has it. -/
namespace Talmud.TheHolyOneWantsTheHeart
open Catalog

def paragraph13 : List String := ["וכי", "הוה", "מטי", "רב", "יהודה", "אשה", "שכובשת", "ירק", "בקדירה", "ואמרי", "לה", "זיתים", "שכבשן", "בטרפיהן", "טהורים", "אמר", "הויות", "דרב", "ושמואל", "קא", "חזינא", "הכא", "ואנן", "קא", "מתנינן", "בעוקצין", "תלת", "סרי", "מתיבתא"]
def paragraph14 : List String := ["ורב", "יהודה", "שליף", "מסאני", "ואתא", "מטרא", "ואנן", "צוחינן", "וליכא", "דמשגח", "בן", "אלא", "הקב\"ה", "ליבא", "בעי", "דכתיב", "(שמואל", "א", "טז,", "ז)", "וה'", "יראה", "ללבב"]

def words : List String := paragraph13 ++ paragraph14
abbrev greater (heartA heartB : Bool) (learnA learnB : Nat) : Bool := (heartA && !heartB) || ((heartA == heartB) && decide (learnB ≤ learnA))

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 17).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 7 = ["ואנן", "קא", "מתנינן", "בעוקצין", "תלת", "סרי", "מתיבתא"]) ∧
    (greater true false 1 13 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 3 = ["ליבא", "בעי", "דכתיב"]) ∧
    (greater false true a b = false) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TheHolyOneWantsTheHeart
