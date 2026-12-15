import VerifiedTalmud.Catalog
/-! 11a:16–17. The mishna allows preserving only what can be eaten during the Festival, and freshly salted fish seems inedible. The Nat counts pressings of the fish. Pressed sixty times it is edible, as was done for Shmuel and for Rava at the Exilarch’s house; fewer pressings, in this model, do not make it edible. -/
namespace Talmud.SixtyPressingsOfSaltedFish
open Catalog

def paragraph16 : List String := ["ואיכא", "דאמרי", "שרי", "להו", "רבא", "מיצד", "מיזל", "אייתויי", "ומימלח", "אמר", "ליה", "אביי", "והא", "אנן", "כבשין", "שהוא", "יכול", "לאכול", "מהן", "כובשן", "תנן"]
def paragraph17 : List String := ["אמר", "ליה", "הני", "נמי", "מיתאכלי", "אגב", "איצצא", "כי", "הא", "דשמואל", "עבדו", "ליה", "שיתין", "איצצי", "ואכל", "רבא", "איקלע", "לבי", "ריש", "גלותא", "עבדי", "ליה", "שיתין", "איצצי", "ואכל"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayPreserve (edibleDuringFestival : Bool) (pressings : Nat) : Bool := edibleDuringFestival || decide (60 ≤ pressings)
abbrev permitter : Person := «rava»
abbrev objector : Person := «abaye»
abbrev precedent : Person := «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 12 = ["אמר", "ליה", "אביי", "והא", "אנן", "כבשין", "שהוא", "יכול", "לאכול", "מהן", "כובשן", "תנן"]) ∧
    (permitter = «rava» ∧ objector = «abaye» ∧ mayPreserve false 0 = false ∧ mayPreserve true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 3 = ["שיתין", "איצצי", "ואכל"]) ∧
    (precedent = «shmuel-(amora)» ∧ mayPreserve false 60 = true ∧ mayPreserve false 59 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixtyPressingsOfSaltedFish
