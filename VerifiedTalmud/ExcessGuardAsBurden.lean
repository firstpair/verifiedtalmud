import VerifiedTalmud.Catalog
/-! 51b:17–18. The flag marks a restraint beyond what the animal needs. Ḥananya, whose ruling Shmuel adopts, never counts it as a burden. Give each donkey a position on the road, with smaller numbers further ahead. -/
namespace Talmud.ExcessGuardAsBurden
open Catalog

def paragraph17 : List String := ["אלא", "לאו", "חתול", "איכא", "בינייהו", "תנא", "קמא", "סבר", "כיון", "דסגי", "לה", "במיתנא", "בעלמא", "משאוי", "הוא", "וחנניה", "סבר", "כל", "נטירותא", "יתירתא", "לא", "אמרינן", "משאוי", "הוא", "אמר", "רב", "הונא", "בר", "חייא", "אמר", "שמואל", "הלכה", "כחנניה"]
def paragraph18 : List String := ["לוי", "בריה", "דרב", "הונא", "בר", "חייא", "ורבה", "בר", "רב", "הונא", "הוו", "קאזלי", "באורחא", "קדמיה", "חמרא", "דלוי", "לחמרא", "דרבה", "בר", "רב", "הונא", "חלש", "דעתיה", "דרבה", "בר", "רב", "הונא", "אמר", "אימא", "ליה", "מילתא", "כי", "היכי"]

def words : List String := paragraph17 ++ paragraph18
abbrev burdenFirst (excess : Bool) := excess
abbrev burdenHananya (_excess : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 25).take 5 = ["רב", "הונא", "בר", "חייא", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 1 = ["שמואל"]) else
  if p = «levi-b-rav-huna-b-rav-chiya» then decide ((words.drop 33).take 2 = ["לוי", "בריה"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 39).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-rav-huna-b-rav-chiya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 8).take 7 = ["כיון", "דסגי", "לה", "במיתנא", "בעלמא", "משאוי", "הוא"] ∧
     (words.drop 17).take 7 = ["כל", "נטירותא", "יתירתא", "לא", "אמרינן", "משאוי", "הוא"]) ∧
    (burdenFirst e ≠ burdenHananya e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l r : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-rav-huna-b-rav-chiya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 46).take 8 = ["קדמיה", "חמרא", "דלוי", "לחמרא", "דרבה", "בר", "רב", "הונא"]) ∧
    (l < r → ¬ r ≤ l) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExcessGuardAsBurden
