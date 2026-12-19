import VerifiedTalmud.Catalog
/-! 2a:6–8. Sukka is both scriptural and complex, while the alleyway is rabbinic and simpler. The two explanations diverge when complexity and source cease to align. Encode the stated visual cutoff in whole cubits. Starting at the maximum, any positive addition crosses the line. No measurement of actual vision is inferred. -/
namespace Talmud.AHeightLimitAndTheFormOfTheMishnah
open Catalog

def paragraph6 : List String := ["ואיבעית", "אימא", "בדאורייתא", "נמי", "תני", "תקנתא", "מיהו", "סוכה", "(דנפישי", "מילתה)", "פסיק", "ותני", "פסולה", "מבוי", "דלא", "נפיש", "מיליה", "תני", "תקנתא"]
def paragraph7 : List String := ["מנה\"מ"]
def paragraph8 : List String := ["אמר", "רבה", "דאמר", "קרא", "(ויקרא", "כג,", "מג)", "למען", "ידעו", "דורותיכם", "כי", "בסוכות", "הושבתי", "את", "בני", "ישראל", "עד", "עשרים", "אמה", "אדם", "יודע", "שהוא", "דר", "בסוכה", "למעלה", "מעשרים", "אמה", "אין", "אדם", "יודע", "שדר", "בסוכה", "משום", "דלא", "שלטא", "בה", "עינא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context2ap8 : List String := ["אמר", "רבה", "דאמר", "קרא", "(ויקרא", "כג,", "מג)", "למען", "ידעו", "דורותיכם", "כי", "בסוכות", "הושבתי", "את", "בני", "ישראל", "עד", "עשרים", "אמה", "אדם", "יודע", "שהוא", "דר", "בסוכה", "למעלה", "מעשרים", "אמה", "אין", "אדם", "יודע", "שדר", "בסוכה", "משום", "דלא", "שלטא", "בה", "עינא"]
def context2ap5 : List String := ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]
def statesRemedy (useSource torah complexCase : Bool) := if useSource then !torah else !complexCase
def inView (height : Nat) := height ≤ 20
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context2ap8.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (scriptural many : Bool) :
    ((words.drop 2).take 4 = ["בדאורייתא", "נמי", "תני", "תקנתא"] ∧
     (words.drop 7).take 12 = ["סוכה", "(דנפישי", "מילתה)", "פסיק", "ותני", "פסולה", "מבוי", "דלא", "נפיש", "מיליה", "תני", "תקנתא"]) ∧
    (((context2ap5.drop 0).take 8 = ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]) ∧ (statesRemedy true scriptural many ≠ statesRemedy false scriptural many ↔ scriptural ≠ many)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases scriptural <;> cases many <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 1 = ["מנה\"מ"] ∧
     (words.drop 27).take 3 = ["למען", "ידעו", "דורותיכם"] ∧
     (words.drop 36).take 5 = ["עד", "עשרים", "אמה", "אדם", "יודע"] ∧
     (words.drop 44).take 6 = ["למעלה", "מעשרים", "אמה", "אין", "אדם", "יודע"] ∧
     (words.drop 53).take 4 = ["דלא", "שלטא", "בה", "עינא"]) ∧
    (inView 20 ∧ (inView (20+n) ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold inView
  omega

end Talmud.AHeightLimitAndTheFormOfTheMishnah
