import VerifiedTalmud.Catalog
/-! 5a:1–3. Count the cost of the fence, the cheap price of reeds and the wage of a watchman as one demand each. Ronya, the neighbor, has no catalog entry and Ravina is left unnamed because two sages bear the name. The flags mark that his field was enclosed on all four sides and that he showed he was pleased with the protection. -/
namespace Talmud.SurroundedNeighborRevealed
open Catalog

def paragraph1 : List String := ["רוניא", "אקפיה", "רבינא", "מארבע", "רוחותיו", "אמר", "ליה", "הב", "לי", "כמה", "דגדרי", "לא", "יהיב", "ליה", "הב", "לי", "לפי", "קנים", "בזול", "לא", "יהיב", "ליה", "הב", "לי", "אגר", "נטירותא", "לא", "יהיב", "ליה"]
def paragraph2 : List String := ["יומא", "חד", "הוה", "קא", "גדר", "דיקלי", "אמר", "ליה", "לאריסיה", "זיל", "שקול", "מניה", "קיבורא", "דאהיני", "אזל", "לאתויי", "רמא", "ביה", "קלא", "אמר", "ליה", "גלית", "דעתך", "דמינח", "ניחא", "לך", "לא", "יהא", "אלא", "עיזא", "בעלמא", "מי", "לא", "בעי", "נטירותא", "אמר", "ליה", "עיזא", "בעלמא", "לאו", "לאכלויי", "בעיא", "אמר", "ליה", "ולא", "גברא", "בעית", "דמיכלי", "לה"]
def paragraph3 : List String := ["אתא", "לקמיה", "דרבא", "א\"ל", "זיל", "פייסיה", "במאי", "דאיפייס", "ואי", "לא", "דאיננא", "לך", "דינא", "כרב", "הונא", "אליבא", "דרבי", "יוסי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liable (surrounded showedSatisfaction : Bool) := surrounded && showedSatisfaction

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 79).take 2 = ["לקמיה", "דרבא"]) else
  if p = «rav-huna» then decide ((words.drop 91).take 2 = ["כרב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 94).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["הב", "לי", "אגר", "נטירותא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 50).take 5 = ["גלית", "דעתך", "דמינח", "ניחא", "לך"]) ∧
    (liable true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SurroundedNeighborRevealed
