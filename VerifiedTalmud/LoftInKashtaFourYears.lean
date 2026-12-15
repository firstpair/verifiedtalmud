import VerifiedTalmud.Catalog
/-! 41b:5–6. Witnesses that the man he bought from lived there even one day; the flags mark that the seller lived there and that witnesses exist. If he says “my predecessor bought it from you” he is believed, since he could have said “I bought it from you”; the flags mark that claim and the stronger claim available. -/
namespace Talmud.LoftInKashtaFourYears
open Catalog

def paragraph5 : List String := ["ההוא", "גברא", "דדר", "בקשתא", "בעיליתא", "ארבע", "שני", "אתא", "מארי", "דביתא", "אשכחיה", "א\"ל", "מאי", "בעית", "בהאי", "ביתא", "א\"ל", "מפלניא", "זבינתה", "דזבנה", "מינך", "אתא", "לקמיה", "דר'", "חייא", "א\"ל", "אי", "אית", "לך", "סהדי", "דדר", "בה", "איהו", "דזבנת", "מיניה", "ואפילו", "חד", "יומא", "אוקימנא", "לה", "בידך", "ואי", "לא", "לא"]
def paragraph6 : List String := ["אמר", "רב", "הוה", "יתיבנא", "קמיה", "דחביבי", "ואמרי", "ליה", "וכי", "אין", "אדם", "עשוי", "ליקח", "ולמכור", "בלילה", "וחזיתיה", "לדעתיה", "אי", "א\"ל", "קמאי", "דידי", "זבנה", "מינך", "מהימן", "מיגו", "דאי", "בעי", "א\"ל", "אנא", "זבנתה", "מינך"]

def words : List String := paragraph5 ++ paragraph6
abbrev upheld (sellerLivedThere witnesses : Bool) : Bool := sellerLivedThere && witnesses
abbrev believed (claimsPriorSeller couldClaimOwnPurchase : Bool) : Bool := claimsPriorSeller && couldClaimOwnPurchase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 23).take 2 = ["דר'", "חייא"]) else
  if p = «rav» then decide ((words.drop 44).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 12 = ["אי", "אית", "לך", "סהדי", "דדר", "בה", "איהו", "דזבנת", "מיניה", "ואפילו", "חד", "יומא"]) ∧
    (upheld true true = true ∧ upheld s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 72).take 3 = ["אנא", "זבנתה", "מינך"]) ∧
    (believed true true = true ∧ believed c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LoftInKashtaFourYears
