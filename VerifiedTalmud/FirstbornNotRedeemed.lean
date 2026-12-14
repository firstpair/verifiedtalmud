import VerifiedTalmud.Catalog
/-! 5b:5–7. The first flag is true for Abaye, who holds that a forbidden act takes effect; the second records a verse that excludes the case. The second flag is true because the verse keeps firstborn animals as they are. -/
namespace Talmud.FirstbornNotRedeemed
open Catalog

def paragraph5 : List String := ["והרי", "בכור", "דאמר", "רחמנא", "(במדבר", "יח,", "יז)", "לא", "תפדה", "ותנן", "יש", "להן", "פדיון", "ולתמורותיהן", "פדיון", "חוץ", "מן", "הבכור", "ומן", "המעשר", "אלמא", "לא", "מהני", "תיובתא", "דאביי"]
def paragraph6 : List String := ["אמר", "לך", "שאני", "התם", "דאמר", "קרא", "הם", "בהווייתן", "יהו"]
def paragraph7 : List String := ["ולרבא", "האי", "הם", "למה", "ליה", "הן", "קריבין", "ואין", "תמורתן", "קריבין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev takesEffect (abayeView specialVerse : Bool) := abayeView && !specialVerse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["ולרבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["אלמא", "לא", "מהני", "תיובתא", "דאביי"]) ∧
    (takesEffect true v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 3 = ["הם", "בהווייתן", "יהו"]) ∧
    (takesEffect true true = false ∧ takesEffect false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornNotRedeemed
