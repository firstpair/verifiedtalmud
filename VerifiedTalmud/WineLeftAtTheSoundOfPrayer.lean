import VerifiedTalmud.Catalog
/-! 70a:6. The other drinker thinks that remembering the wine could bring its owner straight back. The model represents the anticipated return, not evidence that it occurred. When the owner is free to return, remembering it supplies the trigger in the explanation attributed to the other drinker. -/
namespace Talmud.WineLeftAtTheSoundOfPrayer
open Catalog

def words : List String := ["ההוא", "ישראל", "ועובד", "כוכבים", "דהוו", "יתיבי", "וקא", "שתו", "חמרא", "שמע", "ישראל", "קל", "צלויי", "בי", "כנישתא", "קם", "ואזל", "אמר", "רבא", "חמרא", "שרי", "מימר", "אמר", "השתא", "מדכר", "ליה", "לחמריה", "והדר", "אתי"]

abbrev possibleReturn (remembers ableToReturn : Bool) := remembers && ableToReturn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 8 = ["שמע", "ישראל", "קל", "צלויי", "בי", "כנישתא", "קם", "ואזל"] ∧
     (words.drop 17).take 4 = ["אמר", "רבא", "חמרא", "שרי"]) ∧
    (possibleReturn true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["השתא", "מדכר", "ליה", "לחמריה", "והדר", "אתי"]) ∧
    (possibleReturn r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WineLeftAtTheSoundOfPrayer
