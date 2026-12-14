import VerifiedTalmud.Catalog
/-! 9a:6–7. The flags record that the request is for food and that the poor man is exposed to contempt, as one in rags is. He is exposed to contempt, so he is clothed at once. -/
namespace Talmud.ExaminedForFoodNotForClothing
open Catalog

def paragraph6 : List String := ["אמר", "רב", "הונא", "בודקין", "למזונות", "ואין", "בודקין", "לכסות", "אי", "בעית", "אימא", "קרא", "ואי", "בעית", "אימא", "סברא"]
def paragraph7 : List String := ["אי", "בעית", "אימא", "סברא", "האי", "קא", "מבזי", "והאי", "לא", "קא", "מבזי", "אי", "בעית", "אימא", "קרא", "(ישעיהו", "נח,", "ז)", "הלא", "פרוש", "לרעב", "לחמך", "בשי\"ן", "כתיב", "פרוש", "והדר", "הב", "ליה", "והתם", "כתיב", "(ישעיהו", "נח,", "ז)", "כי", "תראה", "ערום", "וכסיתו", "כי", "תראה", "לאלתר"]

def words : List String := paragraph6 ++ paragraph7
abbrev examined (forFood exposedToContempt : Bool) := forFood && !exposedToContempt

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["אמר", "רב", "הונא", "בודקין"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 5 = ["בודקין", "למזונות", "ואין", "בודקין", "לכסות"]) ∧
    (examined f c = true ↔ f = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 7 = ["האי", "קא", "מבזי", "והאי", "לא", "קא", "מבזי"]) ∧
    (examined f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ExaminedForFoodNotForClothing
