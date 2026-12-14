import VerifiedTalmud.Catalog
/-! 20a:17–19. Where neither benefits nor loses he is exempt; where he benefits and the owner loses he pays. The flags mark benefit and loss. A yard not for rent and a man who would have rented: he benefits but the owner loses nothing, so it is not one of the clear cases. -/
namespace Talmud.LivingInAnothersYardUnknowingly
open Catalog

def paragraph17 : List String := ["א\"ל", "רב", "חסדא", "לרמי", "בר", "חמא", "לא", "הוית", "גבן", "באורתא", "בתחומא", "דאיבעיא", "לן", "מילי", "מעלייתא", "אמר", "מאי", "מילי", "מעלייתא", "א\"ל", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "או", "אין", "צריך"]
def paragraph18 : List String := ["היכי", "דמי", "אילימא", "בחצר", "דלא", "קיימא", "לאגרא", "וגברא", "דלא", "עביד", "למיגר", "זה", "לא", "נהנה", "וזה", "לא", "חסר", "אלא", "בחצר", "דקיימא", "לאגרא", "וגברא", "דעביד", "למיגר", "זה", "נהנה", "וזה", "חסר"]
def paragraph19 : List String := ["לא", "צריכא", "בחצר", "דלא", "קיימא", "לאגרא", "וגברא", "דעביד", "למיגר", "מאי", "מצי", "אמר", "ליה", "מאי", "חסרתיך", "או", "דלמא", "מצי", "אמר"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev mustPayRent (benefited ownerLost : Bool) := benefited && ownerLost
abbrev clearCase (benefited ownerLost : Bool) := benefited == ownerLost

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 3 = ["רב", "חסדא", "לרמי"]) else
  if p = «rami-b-hama» then decide ((words.drop 3).take 3 = ["לרמי", "בר", "חמא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 43).take 6 = ["זה", "לא", "נהנה", "וזה", "לא", "חסר"]) ∧
    (mustPayRent false l = false ∧ mustPayRent true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 62).take 7 = ["בחצר", "דלא", "קיימא", "לאגרא", "וגברא", "דעביד", "למיגר"]) ∧
    (clearCase true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LivingInAnothersYardUnknowingly
