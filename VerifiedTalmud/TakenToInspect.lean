import VerifiedTalmud.Catalog
/-! 88a:5–8. The flag records whether its price is fixed. The same flag is used. Rav Kahana, who rules in the gourd case, is not modeled because several sages bear the name. -/
namespace Talmud.TakenToInspect
open Catalog

def paragraph5 : List String := ["גופא", "אמר", "שמואל", "הנוטל", "כלי", "מן", "האומן", "לבקרו", "ונאנס", "בידו", "חייב", "והני", "מילי", "הוא", "דקיצי", "דמיה"]
def paragraph6 : List String := ["ההוא", "גברא", "דעל", "לבי", "טבחא", "אגבה", "אטמא", "דבישרא", "בהדי", "דקא", "אגבה", "אתא", "פרשא", "מרמא", "מיניה", "אתא", "לקמיה", "דרב", "יימר", "חייביה", "לשלומי", "דמיה", "והני", "מילי", "הוא", "דקיצי", "דמיה"]
def paragraph7 : List String := ["ההוא", "גברא", "דאייתי", "קארי", "לפום", "נהרא", "אתו", "כולי", "עלמא", "שקול", "קרא", "קרא", "אמר", "להו", "הרי", "הן", "מוקדשין", "לשמים"]
def paragraph8 : List String := ["אתו", "לקמיה", "דרב", "כהנא", "אמר", "להו", "אין", "אדם", "מקדיש", "דבר", "שאינו", "שלו", "וה\"מ", "הוא", "דקיצי", "דמייהו", "אבל", "לא", "קיצי", "דמייהו", "ברשות", "מרייהו", "קיימי", "ושפיר", "אקדיש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev liable (priceFixed : Bool) := priceFixed
abbrev ownerConsecrates (priceFixed : Bool) := !priceFixed

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-yeimar» then decide ((words.drop 33).take 2 = ["דרב", "יימר"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yeimar» = true ∧
     (words.drop 3).take 8 = ["הנוטל", "כלי", "מן", "האומן", "לבקרו", "ונאנס", "בידו", "חייב"]) ∧
    (liable true = true ∧ liable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yeimar» = true ∧
     (words.drop 67).take 6 = ["אין", "אדם", "מקדיש", "דבר", "שאינו", "שלו"]) ∧
    (ownerConsecrates p = true ↔ liable p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TakenToInspect
