import VerifiedTalmud.Catalog
/-! 74b:6. The account of Ravin the Elder and Rav describes crumbly fine flour. Hold the coin-like shine fixed when varying redness for all three classes. Hold redness fixed. Changing the coin-like shine matters exactly for the white flour of Rava’s account. The color flags are varied independently to isolate the two criteria. -/
namespace Talmud.ReadingTheCrust
open Catalog

def words : List String := ["והילכתא", "דסמידא", "בין", "אסמיק", "בין", "לא", "אסמיק", "שריא", "דחיורתא", "אי", "זיג", "כזוזא", "חיורא", "שריא", "אי", "לא", "אסיר", "דשאר", "קמחים", "אסמיק", "אסור", "לא", "אסמיק", "שרי"]
def context74bp4 : List String := ["(איני)", "והא", "רבין", "סבא", "טפליה", "ההיא", "בר", "גוזלא", "לרב", "ואמר", "ליה", "אי", "מעלי", "טפליה", "הב", "לי", "ואיכול", "ההיא", "בסמידא", "דמפריר"]
def context74bp5 : List String := ["והא", "רבא", "איקלע", "לבי", "ריש", "גלותא", "וטפלו", "ליה", "בר", "אווזא", "אמר", "אי", "לא", "דחזיתיה", "דזיג", "כזוזא", "חיורא", "לא", "אכלי", "מיניה", "ואי", "סלקא", "דעתך", "כבולעו", "כך", "פולטו", "מאי", "איריא", "כי", "זיג", "אפילו", "כי", "לא", "זיג", "נמי", "התם", "בחיורתא", "דשריר"]


inductive Flour where
  | fine | white | other
  deriving DecidableEq
def permitted (red shines : Bool) : Flour → Bool
  | .fine => true
  | .white => shines
  | .other => !red

def inPassage (p : Person) : Bool :=
  if p = «ravin-the-elder» then decide ((context74bp4.drop 2).take 2 = ["רבין", "סבא"]) else
  if p = «rav» then decide ((context74bp4.drop 8).take 1 = ["לרב"]) else
  if p = «rava» then decide ((context74bp5.drop 1).take 2 = ["רבא", "איקלע"]) else
  false

theorem redness (x : Flour) (s : Bool) :
    (inPassage «ravin-the-elder» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 7 = ["דסמידא", "בין", "אסמיק", "בין", "לא", "אסמיק", "שריא"] ∧
     (words.drop 17).take 7 = ["דשאר", "קמחים", "אסמיק", "אסור", "לא", "אסמיק", "שרי"]) ∧
    (permitted true s x ≠ permitted false s x ↔ x = .other) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases s <;> decide

theorem shine (x : Flour) (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 9 = ["דחיורתא", "אי", "זיג", "כזוזא", "חיורא", "שריא", "אי", "לא", "אסיר"]) ∧
    (permitted r true x ≠ permitted r false x ↔ x = .white) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases r <;> decide

end Talmud.ReadingTheCrust
