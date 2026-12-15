import VerifiedTalmud.Catalog
/-! 13a:6–7. Houses, slaves and cattle may be bought only for the Festival or for a seller who has nothing to eat. The first flag marks a need of the Festival, the second a seller with nothing to eat. Rava asked about a worker’s wage for one who has nothing to eat; Rav Naḥman says the clause only explains the mishna. Where the seller has nothing to eat, buying is permitted whatever the Festival need. -/
namespace Talmud.BuyingForTheWorkersWage
open Catalog

def paragraph6 : List String := ["מתני׳", "אין", "לוקחין", "בתים", "עבדים", "ובהמה", "אלא", "לצורך", "המועד", "או", "לצורך", "המוכר", "שאין", "לו", "מה", "יאכל:"]
def paragraph7 : List String := ["גמ׳", "בעא", "מיניה", "רבא", "מרב", "נחמן", "שכר", "פעולה", "שאין", "לו", "מה", "יאכל", "מהו", "א\"ל", "תנינא", "או", "לצורך", "המוכר", "שאין", "לו", "מה", "יאכל", "לאתויי", "מאי", "לאו", "לאתויי", "שכר", "פעולה", "א\"ל", "לא", "פרושי", "קא", "מפרש"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayBuy (forFestival sellerHungry : Bool) : Bool := forFestival || sellerHungry

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 3 = ["בעא", "מיניה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 3 = ["אלא", "לצורך", "המועד"]) ∧
    (mayBuy true false = true ∧ mayBuy false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 6 = ["שכר", "פעולה", "שאין", "לו", "מה", "יאכל"]) ∧
    (mayBuy f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BuyingForTheWorkersWage
