import VerifiedTalmud.Catalog
/-! 32a:1–2. Three warnings are counted across the baraita: blood, the first of the dough and the lamp. The proverbs are numbered in the order of the paragraph. -/
namespace Talmud.WhyAtChildbirth
open Catalog

def paragraph1 : List String := ["ראשית", "קראתי", "אתכם", "על", "עסקי", "ראשית", "הזהרתי", "אתכם", "נשמה", "שנתתי", "בכם", "קרויה", "נר", "על", "עסקי", "נר", "הזהרתי", "אתכם", "אם", "אתם", "מקיימים", "אותם", "מוטב", "ואם", "לאו", "הריני", "נוטל", "נשמתכם"]
def paragraph2 : List String := ["ומ\"ש", "בשעת", "לידתן", "אמר", "רבא", "נפל", "תורא", "חדד", "לסכינא", "אביי", "אמר", "תפיש", "תירוס", "אמתא", "בחד", "מחטרא", "ליהוי", "רב", "חסדא", "אמר", "שבקיה", "לרויא", "דמנפשיה", "נפיל", "מר", "עוקבא", "אמר", "רעיא", "חגרא", "ועיזי", "ריהטן", "אבב", "חוטרא", "מילי", "ואבי", "דרי", "חושבנא", "רב", "פפא", "אמר", "אבב", "חנואתא", "נפישי", "אחי", "ומרחמי", "אבב", "בזיוני", "לא", "אחי", "ולא", "מרחמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev soulTaken (keeps : Bool) (warnings : Nat) := !keeps && decide (0 < warnings)
def proverbOf (n : Nat) : Person := if n = 0 then «rava» else if n = 1 then «abaye» else if n = 2 then «rav-chisda» else if n = 3 then «mar-ukva» else «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 31).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 37).take 2 = ["אביי", "אמר"]) else
  if p = «rav-chisda» then decide ((words.drop 45).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 52).take 2 = ["מר", "עוקבא"]) else
  if p = «rav-pappa» then decide ((words.drop 65).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 10 = ["אם", "אתם", "מקיימים", "אותם", "מוטב", "ואם", "לאו", "הריני", "נוטל", "נשמתכם"]) ∧
    (soulTaken k 3 = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 33).take 4 = ["נפל", "תורא", "חדד", "לסכינא"]) ∧
    (proverbOf 0 = «rava» ∧ proverbOf 1 = «abaye» ∧ proverbOf 2 = «rav-chisda» ∧ proverbOf 3 = «mar-ukva» ∧ proverbOf 4 = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyAtChildbirth
