import VerifiedTalmud.Catalog
/-! 28b:1–3. She performs ḥalitza instead; the first flag marks such a prohibition. By Torah law the first woman is bound to him, so the sister is the sister of one bound to him; the second flag marks that tie. -/
namespace Talmud.SisterOfTheBoundWidow
open Catalog

def paragraph1 : List String := ["איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת", "התם", "איסור", "מצוה", "לחודה", "הכא", "איסור", "מצוה", "ואחותה"]
def paragraph2 : List String := ["ס\"ד", "אמינא", "ליקום", "איסור", "מצוה", "במקום", "איסור", "ערוה", "ותתייבם", "קמ\"ל"]
def paragraph3 : List String := ["ותתייבם", "כיון", "דמדאורייתא", "רמיא", "קמיה", "קא", "פגע", "באחות", "זקוקתו", "סד\"א", "משום", "מצוה", "עבוד", "רבנן", "קמ\"ל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev levirate (mitzvaBan sisterBound : Bool) := !mitzvaBan && !sisterBound

theorem textualCase (s : Bool) :
    ((words.drop 0).take 7 = ["איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת"]) ∧
    (levirate true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 30).take 4 = ["קא", "פגע", "באחות", "זקוקתו"]) ∧
    (levirate m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SisterOfTheBoundWidow
