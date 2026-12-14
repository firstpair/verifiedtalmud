import VerifiedTalmud.Catalog
/-! 117b:10–11. Abaye objects that he saved himself with another’s property; Rabba answers that the donkey’s owner was a pursuer from the outset. The first flag marks the destruction, the second that the owner was the pursuer. Rabba holds that he is exempt because at that moment he was liable with his life. -/
namespace Talmud.DonkeyThatRockedTheFerry
open Catalog

def paragraph10 : List String := ["ההוא", "גברא", "דאקדים", "ואסיק", "חמרא", "למברא", "קמי", "דסליקו", "אינשי", "במברא", "בעי", "לאטבועי", "אתא", "ההוא", "גברא", "מלח", "ליה", "לחמרא", "דההוא", "גברא", "ושדייה", "לנהרא", "וטבע", "אתא", "לקמיה", "דרבה", "פטריה", "אמר", "ליה", "אביי", "והא", "מציל", "עצמו", "בממון", "חבירו", "הוא", "א\"ל", "האי", "מעיקרא", "רודף", "הוה"]
def paragraph11 : List String := ["רבה", "לטעמיה", "דאמר", "רבה", "רודף", "שהיה", "רודף", "אחר", "חבירו", "להורגו", "ושיבר", "את", "הכלים", "בין", "של", "נרדף", "בין", "של", "כל", "אדם", "פטור", "שהרי", "מתחייב", "בנפשו"]

def words : List String := paragraph10 ++ paragraph11
abbrev liableForLoss (destroyed ownerWasPursuer : Bool) := destroyed && !ownerWasPursuer
abbrev pursuerPays (brokeVessels capitalLiable : Bool) := brokeVessels && !capitalLiable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 25).take 1 = ["דרבה"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 4 = ["האי", "מעיקרא", "רודף", "הוה"]) ∧
    (liableForLoss true true = false ∧ liableForLoss true false = true ∧ liableForLoss false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 61).take 4 = ["פטור", "שהרי", "מתחייב", "בנפשו"]) ∧
    (pursuerPays true true = false ∧ pursuerPays true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyThatRockedTheFerry
