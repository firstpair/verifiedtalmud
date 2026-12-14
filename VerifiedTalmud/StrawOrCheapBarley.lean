import VerifiedTalmud.Catalog
/-! 20a:14–15. The first two flags say whether the value of straw and the reduced value of barley are charged. The third selects Rabba’s view over Rava’s. The baraita cited for Rabba gives Rabbi Shimon ben Yoḥai’s statement that only the value of straw is paid. -/
namespace Talmud.StrawOrCheapBarley
open Catalog

def paragraph14 : List String := ["ואם", "נהנית", "משלמת", "[וכו']", "וכמה", "רבה", "אמר", "דמי", "עמיר", "רבא", "אמר", "דמי", "שעורים", "בזול"]
def paragraph15 : List String := ["תניא", "כוותיה", "דרבה", "תניא", "כוותיה", "דרבא", "תניא", "כוותיה", "דרבה", "רבי", "שמעון", "בן", "יוחי", "אמר", "אין", "משלמת", "אלא", "דמי", "עמיר", "בלבד"]

def words : List String := paragraph14 ++ paragraph15
abbrev charged (straw cheapBarley followsRabba : Bool) := if followsRabba then straw else cheapBarley
def taughtStrawOnly (p : Person) : Bool := decide (p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 4 = ["רבה", "אמר", "דמי", "עמיר"]) else
  if p = «rava» then decide ((words.drop 9).take 4 = ["רבא", "אמר", "דמי", "שעורים"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 9 = ["רבה", "אמר", "דמי", "עמיר", "רבא", "אמר", "דמי", "שעורים", "בזול"]) ∧
    (charged s b true = s ∧ charged s b false = b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 6 = ["אין", "משלמת", "אלא", "דמי", "עמיר", "בלבד"]) ∧
    (taughtStrawOnly «shimon-bar-yochai» = true ∧ ∀ p : Person, taughtStrawOnly p = true → p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.StrawOrCheapBarley
