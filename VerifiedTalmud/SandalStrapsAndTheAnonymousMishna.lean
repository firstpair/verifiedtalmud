import VerifiedTalmud.Catalog
/-! 112b:1–2. The first flag marks a broken outer strap, the second a broken inner one. Here the sandal is not fit for its usual purpose, so it is no longer a utensil. The number counts straps broken and repaired. After one is repaired the sandal is still impure with treading impurity; after the second it is pure of that impurity, whichever strap it was. Plain Rabbi Yoḥanan is rabbi-yochanan-b-napacha. -/
namespace Talmud.SandalStrapsAndTheAnonymousMishna
open Catalog

def paragraph1 : List String := ["דלמילתיה", "מנא", "הוא", "אבל", "הכא", "למילתיה", "לאו", "מנא", "הוא"]
def paragraph2 : List String := ["ומי", "א\"ר", "יוחנן", "הכי", "והאמר", "רבי", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "סנדל", "שנפסקה", "אחת", "מאזניו", "ותיקנה", "טמא", "מדרס", "(נפסקה", "שניה", "ותיקנה", "טהור", "מלטמא", "מדרס", "אבל", "טמא", "מגע", "מדרס)", "מאי", "לאו", "לא", "שנא", "פנימית", "ולא", "שנא", "חיצונה"]

def words : List String := paragraph1 ++ paragraph2
abbrev usable (outerBroken innerBroken : Bool) : Bool := !outerBroken && !innerBroken
abbrev midrasImpure (strapsBroken : Nat) : Bool := decide (strapsBroken < 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["אבל", "הכא", "למילתיה", "לאו", "מנא", "הוא"]) ∧
    (usable o false = !o ∧ usable o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 3 = ["הלכה", "כסתם", "משנה"]) ∧
    (midrasImpure 1 = true ∧ midrasImpure 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SandalStrapsAndTheAnonymousMishna
