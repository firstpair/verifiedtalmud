import VerifiedTalmud.Catalog
/-! 80b:1–2. She vowed that bathing is forbidden to her forever unless she bathes in water where flax was soaked; the first flag marks the conditional vow, the second that its condition is repulsive. With both, it causes her disfigurement and he may nullify it. The parallel would be adorning herself with naphtha, but naphtha is filthy (second flag) and cannot be called adornment, so the first flag can never hold together with it. -/
namespace Talmud.VowNotToBathe
open Catalog

def paragraph1 : List String := ["שנית", "אם", "ארחץ", "אם", "לא", "ארחץ", "היכי", "דמי", "אלימא", "דאמרה", "תיתסר", "הנאת", "רחיצה", "לעולם", "עלי", "אם", "לא", "ארחץ", "היום", "למה", "לה", "הפרה", "תתסחי", "אמר", "רב", "יהודה", "דאמרה", "הנאת", "רחיצה", "עלי", "לעולם", "אם", "לא", "ארחץ", "במי", "משרה"]
def paragraph2 : List String := ["דכוותיה", "דקתני", "אם", "לא", "אתקשט", "אם", "לא", "אתקשט", "בנפט", "לכלוך", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev husbandMayAnnul (vowConditional conditionRepulsive : Bool) := vowConditional && conditionRepulsive
abbrev adornmentWithNaphtha (isAdornment filthy : Bool) := isAdornment && !filthy

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 31).take 5 = ["אם", "לא", "ארחץ", "במי", "משרה"]) ∧
    (husbandMayAnnul true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 41).take 6 = ["אם", "לא", "אתקשט", "בנפט", "לכלוך", "הוא"]) ∧
    (adornmentWithNaphtha a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VowNotToBathe
