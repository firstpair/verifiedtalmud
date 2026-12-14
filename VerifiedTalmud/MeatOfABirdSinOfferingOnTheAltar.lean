import VerifiedTalmud.Catalog
/-! 58a:10–11. The flags mark that an item is called an offering, that part of it is burned, and that the test is the name. The meat of a bird sin offering is called an offering but none of it is burned, so the two tests differ. He answers by the name: whatever is called an offering is included, and the bird sin offering is called one, so offering its meat on the altar is forbidden. -/
namespace Talmud.MeatOfABirdSinOfferingOnTheAltar
open Catalog

def paragraph10 : List String := ["בעי", "רמי", "בר", "חמא", "מרב", "חסדא", "המעלה", "מבשר", "חטאת", "העוף", "ע\"ג", "המזבח", "מהו"]
def paragraph11 : List String := ["כל", "שממנו", "לאישים", "אמר", "רחמנא", "והאי", "אין", "ממנו", "לאישים", "או", "דלמא", "כל", "ששמו", "קרבן", "והאי", "נמי", "שמו", "קרבן", "אמר", "ליה", "כל", "ששמו", "קרבן", "והאי", "נמי", "שמו", "קרבן"]

def words : List String := paragraph10 ++ paragraph11
abbrev included (named burned byName : Bool) : Bool := if byName then named else burned
abbrev answeredBy (asker : Person) : Person := if asker = «rami-b-hama» then «rav-chisda» else asker

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 4).take 3 = ["מרב", "חסדא", "המעלה"]) else
  false

theorem textualCase (n b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 6).take 4 = ["המעלה", "מבשר", "חטאת", "העוף"]) ∧
    (included true false false = false ∧ included true false true = true ∧ included n b true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 7 = ["כל", "ששמו", "קרבן", "והאי", "נמי", "שמו", "קרבן"]) ∧
    (answeredBy «rami-b-hama» = «rav-chisda» ∧ included true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatOfABirdSinOfferingOnTheAltar
