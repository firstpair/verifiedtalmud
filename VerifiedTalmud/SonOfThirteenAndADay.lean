import VerifiedTalmud.Catalog
/-! 63b:15. A son of thirteen years and a day, a daughter of twelve years and a day; the baraita continues on 64a. Years are full years before the extra day. -/
namespace Talmud.SonOfThirteenAndADay
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "חסדא", "בני", "זה", "בן", "י\"ג", "שנה", "ויום", "אחד", "בתי", "זו", "בת", "י\"ב", "שנה", "ויום", "אחד"]

abbrev majorityAge (male : Bool) : Nat := if male then 13 else 12
abbrev ofAge (male : Bool) (years : Nat) : Bool := decide (years ≥ majorityAge male)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 3 = ["בני", "זה", "בן"]) ∧
    (majorityAge true = 13 ∧ majorityAge false = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 3 = ["בתי", "זו", "בת"]) ∧
    (ofAge true 13 = true ∧ ofAge true 12 = false ∧ ofAge false 12 = true ∧ ofAge false 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonOfThirteenAndADay
