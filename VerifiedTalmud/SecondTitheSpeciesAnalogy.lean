import VerifiedTalmud.Catalog
/-! 82a:1–2. Not itself tithe, so purchased wheat qualifies. Not of tithe species, so purchased wheat excluded. -/
namespace Talmud.SecondTitheSpeciesAnalogy
open Catalog

def paragraph1 : List String := ["ושלמים", "שם", "שם", "ממעשר", "[ומינה]", "מה", "שלמים", "אין", "גופן", "מעשר", "אף", "תודה", "נמי", "אין", "גופה", "מעשר", "והני", "חיטי", "הלקוחות", "במעות", "מעשר", "שני", "נמי", "אין", "גופן", "מעשר"]
def paragraph2 : List String := ["אימא", "טעמא", "דידי", "תודה", "מהיכא", "קא", "ילפינא", "לה", "משלמים", "ושלמים", "שם", "שם", "ממעשר", "מה", "שלמים", "אין", "מין", "מעשר", "אף", "תודה", "אין", "מין", "מעשר", "לאפוקי", "חיטין", "הלקוחות", "במעות", "מעשר", "שני", "דמין", "מעשר", "נינהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowedFromPurchasedWheat4452 (excludeSameSpecies : Bool) : Bool := !excludeSameSpecies

theorem textualCase  :
    ((words.drop 7).take 3 = ["אין", "גופן", "מעשר"]) ∧
    (allowedFromPurchasedWheat4452 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 3 = ["אין", "מין", "מעשר"]) ∧
    (allowedFromPurchasedWheat4452 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheSpeciesAnalogy
