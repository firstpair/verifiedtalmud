import VerifiedTalmud.Catalog
/-! 111a:3–4. The first flag marks Rav Ḥisda’s explanation in accordance with Rav, the second that the baraita fits it. Rav Sheshet supports it from the baraita that follows. The deaf-mute leaves with a bill of divorce, while the minor waits until she grows up and performs ḥalitza. -/
namespace Talmud.MinorAndDeafSistersMarriedToBrothers
open Catalog

def paragraph3 : List String := ["אמר", "רב", "ששת", "הכי", "נמי", "מיסתברא", "כדקא", "מתרץ", "רב", "חסדא", "אליבא", "דרב"]
def paragraph4 : List String := ["דתניא", "שני", "אחין", "נשואין", "שתי", "אחיות", "יתומות", "קטנה", "וחרשת", "מת", "בעלה", "של", "קטנה", "חרשת", "יוצאה", "בגט", "וקטנה", "תמתין", "עד", "שתגדיל", "ותחלוץ"]

def words : List String := paragraph3 ++ paragraph4
abbrev reasonable (hisdaReading baraitaFits : Bool) : Bool := hisdaReading && baraitaFits
abbrev waitsForHalitza (minor deaf : Bool) : Bool := minor && !deaf

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 1 = ["חסדא"]) else
  if p = «rav» then decide ((words.drop 11).take 1 = ["דרב"]) else
  false

theorem textualCase (h b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "ששת", "הכי", "נמי", "מיסתברא"]) ∧
    (reasonable h b = true ↔ h = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 8 = ["חרשת", "יוצאה", "בגט", "וקטנה", "תמתין", "עד", "שתגדיל", "ותחלוץ"]) ∧
    (waitsForHalitza true false = true ∧ waitsForHalitza false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorAndDeafSistersMarriedToBrothers
