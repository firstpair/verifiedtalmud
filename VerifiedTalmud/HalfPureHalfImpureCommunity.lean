import VerifiedTalmud.Catalog
/-! 80a:7–8. The flags mark that the community is exactly half pure and half impure, and that a communal offering may not be divided, as Rabbi Yehuda holds. With both, one is made impure so that the impure majority all offer in impurity. The flags mark that we follow Ulla and that the one chosen is pure. He is sent on a distant journey rather than made impure. -/
namespace Talmud.HalfPureHalfImpureCommunity
open Catalog

def paragraph7 : List String := ["אלא", "ה\"ק", "אי", "איכא", "תנא", "דסבר", "לה", "כתנא", "קמא", "דאמר", "פלגא", "ופלגא", "לא", "עבדי", "כולהו", "בטומאה", "וסבר", "לה", "כרבי", "יהודה", "דאמר", "אין", "קרבן", "ציבור", "חלוק", "מטמאין", "אחד", "מהן", "בשרץ"]
def paragraph8 : List String := ["ועולא", "אמר", "משלחין", "אחד", "מהן", "לדרך", "רחוקה", "ויטמאנו", "בשרץ"]

def words : List String := paragraph7 ++ paragraph8
abbrev defileOne (exactHalf undivided : Bool) : Bool := exactHalf && undivided
abbrev sendAway (ullaView pureOne : Bool) : Bool := ullaView && pureOne

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["כרבי", "יהודה", "דאמר"]) else
  if p = «ulla» then decide ((words.drop 29).take 2 = ["ועולא", "אמר"]) else
  false

theorem textualCase (h u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 21).take 4 = ["אין", "קרבן", "ציבור", "חלוק"]) ∧
    (defileOne h u = true ↔ h = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases u <;> decide

theorem consequence (u p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 31).take 5 = ["משלחין", "אחד", "מהן", "לדרך", "רחוקה"]) ∧
    (sendAway u p = true ↔ u = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

end Talmud.HalfPureHalfImpureCommunity
