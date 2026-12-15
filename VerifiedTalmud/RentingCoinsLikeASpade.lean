import VerifiedTalmud.Catalog
/-! 69b:4. He compared coins to a spade, which may be rented; the flags mark that the item returns itself and that its wear is known. A spade comes back as it was and its wear is known; coins are not returned themselves and their wear is not known, so renting them is a loan with interest. His money was lost. -/
namespace Talmud.RentingCoinsLikeASpade
open Catalog

def words : List String := ["רב", "חמא", "הוה", "מוגר", "זוזי", "בפשיטא", "ביומא", "כלו", "זוזי", "דרב", "חמא", "הוא", "סבר", "מאי", "שנא", "ממרא", "ולא", "היא", "מרא", "הדרא", "בעינא", "וידיע", "פחתיה", "זוזי", "לא", "הדרי", "בעינייהו", "ולא", "ידיע", "פחתיה"]

abbrev rentable (returnsSame depreciationKnown : Bool) : Bool := returnsSame && depreciationKnown

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 0).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 11).take 5 = ["הוא", "סבר", "מאי", "שנא", "ממרא"]) ∧
    (rentable true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k r : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 23).take 7 = ["זוזי", "לא", "הדרי", "בעינייהו", "ולא", "ידיע", "פחתיה"]) ∧
    (rentable false k = false ∧ rentable r false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

end Talmud.RentingCoinsLikeASpade
