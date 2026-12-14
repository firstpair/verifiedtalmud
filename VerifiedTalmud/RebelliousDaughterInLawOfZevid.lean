import VerifiedTalmud.Catalog
/-! 63b:9. They said she forfeits them; the second flag marks that the law was settled, as their statement assumes. Rava raised the question and left it unresolved (reported by Rav Kahana, who is not modeled because the catalog cannot yet tell his entries apart), so no forfeiture follows from a settled law. -/
namespace Talmud.RebelliousDaughterInLawOfZevid
open Catalog

def words : List String := ["כלתיה", "דרב", "זביד", "אימרדא", "הוה", "תפיסא", "חד", "שירא", "יתיב", "אמימר", "ומר", "זוטרא", "ורב", "אשי", "ויתיב", "רב", "גמדא", "גבייהו", "יתבי", "וקאמרי", "מרדה", "הפסידה", "בלאותיה", "קיימין", "אמר", "להו", "רב", "גמדא", "משום", "דרב", "זביד", "גברא", "רבה", "מחניפיתו", "ליה", "והאמר", "רב", "כהנא", "מיבעיא", "בעי", "רבא", "ולא", "פשיט", "איכא", "דאמרי", "יתבי", "וקאמרי", "מרדה", "לא", "הפסידה", "בלאותיה", "קיימין", "אמר", "להו", "רב", "גמדא"]

abbrev forfeitsWornClothes (rebelled settled : Bool) := rebelled && settled

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 2 = ["דרב", "זביד"]) else
  if p = «amemar» then decide ((words.drop 9).take 1 = ["אמימר"]) else
  if p = «mar-zutra» then decide ((words.drop 10).take 2 = ["ומר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["ורב", "אשי"]) else
  if p = «rav-gamda» then decide ((words.drop 15).take 2 = ["רב", "גמדא"]) else
  if p = «rava» then decide ((words.drop 39).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-gamda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 4 = ["מרדה", "הפסידה", "בלאותיה", "קיימין"]) ∧
    (forfeitsWornClothes true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-gamda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 5 = ["מיבעיא", "בעי", "רבא", "ולא", "פשיט"]) ∧
    (forfeitsWornClothes r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RebelliousDaughterInLawOfZevid
