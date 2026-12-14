import VerifiedTalmud.Catalog
/-! 73b:3–5. Rava’s final reason is that the animals count as fixed in place. Rav Huna bar Yehuda cites this teaching against Rava. -/
namespace Talmud.FixedPlaceAndMixedOfferings
open Catalog

def paragraph3 : List String := ["א\"ל", "ההוא", "מרבנן", "לרבא", "אלא", "מעתה", "מגיסא", "אסירא"]
def paragraph4 : List String := ["משום", "שמא", "יבאו", "י'", "כהנים", "בבת", "אחת", "ויקחו", "בעשרה", "כהנים", "בבת", "אחת", "מי", "אפשר", "אלא", "אמר", "רבא", "משום", "קבוע"]
def paragraph5 : List String := ["אמר", "רבא", "השתא", "דאמרי", "רבנן", "לא", "נקריב", "אי", "נקריב", "לא", "מרצי", "איתיביה", "רב", "הונא", "בר", "יהודה", "לרבא", "חטאת", "שנתערבה", "בעולה", "ועולה", "שנתערבה", "בחטאת", "אפי'", "אחת", "בריבוא", "ימותו", "כולן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev followsMajority (fixedInPlace : Bool) := !fixedInPlace
abbrev die (mixedIn total : Nat) : Nat := if mixedIn = 0 then 0 else total

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 2 = ["אמר", "רבא"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 40).take 3 = ["הונא", "בר", "יהודה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 22).take 5 = ["אלא", "אמר", "רבא", "משום", "קבוע"]) ∧
    (followsMajority k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 51).take 4 = ["אחת", "בריבוא", "ימותו", "כולן"]) ∧
    (die 1 10000 = 10000 ∧ die 0 10000 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedPlaceAndMixedOfferings
