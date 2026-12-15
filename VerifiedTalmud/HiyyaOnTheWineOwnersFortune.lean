import VerifiedTalmud.Catalog
/-! 98a:6. He attributes the souring to the owner’s fortune. The model assigns this particular loss to whoever owns the wine when it sours. The aligned explanation places the wine with the buyer at souring. With a completed transfer the seller bears none of this loss. -/
namespace Talmud.HiyyaOnTheWineOwnersFortune
open Catalog

def words : List String := ["ופליגא", "דרב", "חייא", "בר", "יוסף", "דאמר", "רב", "חייא", "בר", "יוסף", "חמרא", "מזלא", "דמריה", "גרים", "שנא'", "(חבקוק", "ב,", "ה)", "ואף", "כי", "היין", "בוגד", "גבר", "יהיר", "וגו'"]

abbrev bearsLoss (ownsWhenSour soured : Bool) := ownsWhenSour && soured

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 6).take 4 = ["רב", "חייא", "בר", "יוסף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 10).take 4 = ["חמרא", "מזלא", "דמריה", "גרים"]) ∧
    (bearsLoss o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 18).take 6 = ["ואף", "כי", "היין", "בוגד", "גבר", "יהיר"]) ∧
    (bearsLoss false s = false ∧ bearsLoss true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HiyyaOnTheWineOwnersFortune
