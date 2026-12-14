import VerifiedTalmud.Catalog
/-! 74b:4–5. The first flag marks fine flour, which crumbles and lets the blood out. The second flag marks a crust as clear as a white coin. -/
namespace Talmud.PastryCrustClearAsSilver
open Catalog

def paragraph4 : List String := ["(איני)", "והא", "רבין", "סבא", "טפליה", "ההיא", "בר", "גוזלא", "לרב", "ואמר", "ליה", "אי", "מעלי", "טפליה", "הב", "לי", "ואיכול", "ההיא", "בסמידא", "דמפריר"]
def paragraph5 : List String := ["והא", "רבא", "איקלע", "לבי", "ריש", "גלותא", "וטפלו", "ליה", "בר", "אווזא", "אמר", "אי", "לא", "דחזיתיה", "דזיג", "כזוזא", "חיורא", "לא", "אכלי", "מיניה", "ואי", "סלקא", "דעתך", "כבולעו", "כך", "פולטו", "מאי", "איריא", "כי", "זיג", "אפילו", "כי", "לא", "זיג", "נמי", "התם", "בחיורתא", "דשריר"]

def words : List String := paragraph4 ++ paragraph5
abbrev eaten (fineFlour clear : Bool) := fineFlour || clear

def inPassage (p : Person) : Bool :=
  if p = «ravin-the-elder» then decide ((words.drop 2).take 2 = ["רבין", "סבא"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["לרב"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["רבא", "איקלע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravin-the-elder» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 3 = ["ההיא", "בסמידא", "דמפריר"]) ∧
    (eaten true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «ravin-the-elder» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 9 = ["אי", "לא", "דחזיתיה", "דזיג", "כזוזא", "חיורא", "לא", "אכלי", "מיניה"]) ∧
    (eaten false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PastryCrustClearAsSilver
