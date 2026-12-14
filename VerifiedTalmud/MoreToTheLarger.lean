import VerifiedTalmud.Catalog
/-! 117b:5. Record the direction of the question. Take shares in proportion to numbers, one plot a head. -/
namespace Talmud.MoreToTheLarger
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "בשלמא", "למ\"ד", "ליוצאי", "מצרים", "נתחלקה", "הארץ", "היינו", "דכתיב", "(במדבר", "כו,", "נד)", "לרב", "תרבה", "נחלתו", "ולמעט", "תמעיט", "נחלתו"]

abbrev addressedTo (p : Person) : Option Person := if p = «rav-pappa» then some «abaye» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "רב", "פפא", "לאביי"]) ∧
    (addressedTo «rav-pappa» = some «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (few many : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 6 = ["לרב", "תרבה", "נחלתו", "ולמעט", "תמעיט", "נחלתו"]) ∧
    (few < many → ¬ many ≤ few) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MoreToTheLarger
