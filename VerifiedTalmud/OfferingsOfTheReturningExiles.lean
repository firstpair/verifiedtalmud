import VerifiedTalmud.Catalog
/-! 15b:9–10. The first flag marks a deliberate sin, the second an emergency ruling. Rabbi Yoḥanan answers that it was an emergency ruling. Bulls and goats, twelve each in Ezra 8:35, match the twelve tribes; the lambs, seventy-seven there, match nothing, so the offerings were an emergency ruling. -/
namespace Talmud.OfferingsOfTheReturningExiles
open Catalog

def paragraph9 : List String := ["והיכי", "מקרבי", "להו", "והרי", "מזידין", "הוו", "אמר", "רבי", "יוחנן", "הוראת", "שעה", "היתה"]
def paragraph10 : List String := ["הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "בשלמא", "פרים", "ושעירי'", "כנגד", "שנים", "עשר", "שבטים", "אלא", "כבשים", "כנגד", "מי", "אלא", "הוראת", "שעה", "היתה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayOffer (deliberate emergency : Bool) : Bool := !deliberate || emergency
abbrev correspondsToTribes (count tribes : Nat) : Bool := count == tribes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["הוראת", "שעה", "היתה"]) ∧
    (mayOffer true true = true ∧ mayOffer true false = false ∧ mayOffer false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 4 = ["אלא", "כבשים", "כנגד", "מי"]) ∧
    (correspondsToTribes 12 12 = true ∧ correspondsToTribes 77 12 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingsOfTheReturningExiles
