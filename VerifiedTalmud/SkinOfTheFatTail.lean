import VerifiedTalmud.Catalog
/-! 28a:6–7. Rav Huna holds that the skin is not like the tail, so it is eaten and not burned. Rava supplies the verse. For Rav Ḥisda the skin is burned with the tail, except in a kid, whose tail is not offered. For Rav Huna it is not burned. -/
namespace Talmud.SkinOfTheFatTail
open Catalog

def paragraph6 : List String := ["רב", "הונא", "אמר", "עור", "אליה", "לאו", "כאליה", "דמי", "אמר", "רבא", "מ\"ט", "דרב", "הונא", "(ויקרא", "ג,", "ט)", "חלבו", "האליה", "ולא", "עור", "האליה"]
def paragraph7 : List String := ["רב", "חסדא", "אמר", "לעולם", "עור", "האליה", "כאליה", "דמי", "והכא", "במאי", "עסקינן", "באליה", "של", "גדי"]

def words : List String := paragraph6 ++ paragraph7
abbrev intentIsPiggul (skinCountsAsTail eatTomorrow : Bool) := !skinCountsAsTail && eatTomorrow
abbrev skinBurned (p : Person) (kid : Bool) : Bool := (if p = «rav-chisda» then true else false) && !kid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["רב", "הונא", "אמר", "עור"]) else
  if p = «rava» then decide ((words.drop 8).take 2 = ["אמר", "רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 4 = ["רב", "חסדא", "אמר", "לעולם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 5 = ["חלבו", "האליה", "ולא", "עור", "האליה"]) ∧
    (intentIsPiggul s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 32).take 3 = ["באליה", "של", "גדי"]) ∧
    (skinBurned «rav-chisda» false = true ∧ skinBurned «rav-chisda» true = false ∧ skinBurned «rav-huna» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkinOfTheFatTail
