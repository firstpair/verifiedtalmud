import VerifiedTalmud.Catalog
/-! 110a:8–9. The first flag marks a Sura mortgage, the second that he holds the deed. The Sages arranged that the owner pays the tax there, so he is not believed. Ravina is ravina-(i), the colleague of Rav Ashi. The first flag marks that the owner failed to protest, the second that he paid the tax. Having not protested, he caused his own loss. -/
namespace Talmud.SuraMortgageAndTheDitchTax
open Catalog

def paragraph8 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "אלא", "מעתה", "האי", "משכנתא", "דסורא", "דכתבי", "הכי", "במישלם", "שניא", "אלין", "תיפוק", "ארעא", "דא", "בלא", "כסף", "היכא", "דכבשיה", "לשטר", "משכנתא", "ואמר", "לקוחה", "היא", "בידי", "הכי", "נמי", "דמהימן", "וכי", "מתקני", "רבנן", "מילתא", "דאתי", "בה", "[לידי]", "פסידא", "א\"ל", "התם", "תקינו", "ליה", "רבנן", "דמרי", "ארעא", "יהיב", "טסקא", "וכרי", "כריא"]
def paragraph9 : List String := ["ארעא", "דלית", "לה", "כריא", "ולא", "יהיב", "טסקא", "מאי", "א\"ל", "איבעי", "ליה", "למחויי", "לא", "אימחא", "מאי", "איהו", "הוא", "דאפסיד", "אנפשיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev believedAsPurchase (suraMortgage heldDeed : Bool) : Bool := heldDeed && !suraMortgage
abbrev ownerLoses (failedToProtest paidTax : Bool) : Bool := failedToProtest && !paidTax

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["א\"ל", "רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 3 = ["האי", "משכנתא", "דסורא"]) ∧
    (believedAsPurchase true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 64).take 4 = ["איהו", "הוא", "דאפסיד", "אנפשיה"]) ∧
    (ownerLoses true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SuraMortgageAndTheDitchTax
