import VerifiedTalmud.Catalog
/-! 104b:6–8. The first flag records whether improper intention disqualifies them; the baraita says it does not, and Rava infers the same for the night. Intention may leave them fit while the night disqualifies them; the flags are independent. -/
namespace Talmud.OvernightAndBurnedBulls
open Catalog

def paragraph6 : List String := ["בעי", "רבי", "ירמיה", "לינה", "מהו", "שתועיל", "בפרים", "הנשרפים", "ובשעירים", "הנשרפים", "מי", "אמרינן", "כי", "מהניא", "לינה", "בבשר", "דבר", "אכילה", "אבל", "הני", "דלאו", "בני", "אכילה", "נינהו", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph7 : List String := ["אמר", "רבא", "הא", "מילתא", "איבעיא", "ליה", "לאביי", "ופשטנא", "ליה", "מהא", "ושוין", "שאם", "חישב", "באכילת", "פרים", "ובשריפתן", "שלא", "עשה", "כלום", "מאי", "לאו", "מדמחשבה", "לא", "פסלה", "לינה", "נמי", "לא", "פסלה"]
def paragraph8 : List String := ["ודלמא", "מחשבה", "הוא", "דלא", "פסלה", "אבל", "לינה", "פסלה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev inferred (intentionDisqualifies overnightDisqualifies : Bool) := intentionDisqualifies || !overnightDisqualifies
abbrev rejoinder (intentionDisqualifies overnightDisqualifies : Bool) := !intentionDisqualifies && overnightDisqualifies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 35).take 1 = ["לאביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 50).take 7 = ["מדמחשבה", "לא", "פסלה", "לינה", "נמי", "לא", "פסלה"]) ∧
    (inferred false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 57).take 8 = ["ודלמא", "מחשבה", "הוא", "דלא", "פסלה", "אבל", "לינה", "פסלה"]) ∧
    (rejoinder i true = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OvernightAndBurnedBulls
