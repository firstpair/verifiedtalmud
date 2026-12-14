import VerifiedTalmud.Catalog
/-! 3a:9. Use whole cubits and the visibility rationale cited in the question to Rav Naḥman bar Yitzḥak. Exactly twenty belongs to the lower interval. Allow natural-number subtraction. The characterization concerns the upper threshold alone. -/
namespace Talmud.RabbahSightLine
open Catalog

def words : List String := ["ורב", "נחמן", "בר", "יצחק", "הניחא", "אי", "לא", "סבירא", "ליה", "הא", "דרבה", "אלא", "אי", "סבירא", "ליה", "הא", "דרבה", "דאמר", "רבה", "כתיב", "(ויקרא", "כג,", "מג)", "למען", "ידעו", "דורותיכם", "כי", "בסכות", "הושבתי", "עד", "עשרים", "אמה", "אדם", "יודע", "שדר", "בסוכה", "למעלה", "מעשרים", "אמה", "אין", "אדם", "יודע", "משום", "דלא", "שלטא", "ביה", "עינא"]

def withinSight (height : Nat) := height ≤ 20

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 1 = ["רבה"]) else
  false

theorem textualCase (h r : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 5 = ["עד", "עשרים", "אמה", "אדם", "יודע"] ∧
     (words.drop 36).take 6 = ["למעלה", "מעשרים", "אמה", "אין", "אדם", "יודע"]) ∧
    ((withinSight h ∧ ¬ withinSight (h+r)) ↔ h ≤ 20 ∧ 20-h < r) := by
  refine ⟨by decide, ?_⟩
  unfold withinSight
  omega

theorem consequence (h r : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 42).take 5 = ["משום", "דלא", "שלטא", "ביה", "עינא"]) ∧
    (withinSight (h-r) ↔ h-20 ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold withinSight
  omega

end Talmud.RabbahSightLine
