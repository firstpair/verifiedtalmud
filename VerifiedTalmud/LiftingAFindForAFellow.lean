import VerifiedTalmud.Catalog
/-! 8a:4–6. The flags record that the find was lifted for the fellow, that the lifter also acquires a share for himself, and Rava’s view. Since the lifter acquires for himself, he acquires for his fellow as well; lifting only for another does not suffice. -/
namespace Talmud.LiftingAFindForAFellow
open Catalog

def paragraph4 : List String := ["אמר", "רמי", "בר", "חמא", "זאת", "אומרת", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"]
def paragraph5 : List String := ["דאי", "סלקא", "דעתך", "לא", "קנה", "חבירו", "תיעשה", "זו", "כמי", "שמונחת", "על", "גבי", "קרקע", "וזו", "כמי", "שמונחת", "על", "גבי", "קרקע", "ולא", "יקנה", "לא", "זה", "ולא", "זה", "אלא", "לאו", "ש\"מ", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"]
def paragraph6 : List String := ["אמר", "רבא", "לעולם", "אימא", "לך", "המגביה", "מציאה", "לחבירו", "לא", "קנה", "חבירו", "והכא", "היינו", "טעמא", "מגו", "דזכי", "לנפשיה", "זכי", "נמי", "לחבריה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fellowAcquires (liftForFellow ownShareToo ravaView : Bool) := if ravaView then ownShareToo else liftForFellow

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 5 = ["אמר", "רמי", "בר", "חמא", "זאת"]) else
  if p = «rava» then decide ((words.drop 44).take 3 = ["אמר", "רבא", "לעולם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["זאת", "אומרת", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"]) ∧
    (fellowAcquires true o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 58).take 6 = ["מגו", "דזכי", "לנפשיה", "זכי", "נמי", "לחבריה"]) ∧
    (fellowAcquires l true true = true ∧ fellowAcquires true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LiftingAFindForAFellow
