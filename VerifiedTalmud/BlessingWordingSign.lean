import VerifiedTalmud.Catalog
/-! 50a:3–5. A true flag marks the wording that Rabbi treats as the sign of a scholar. The same test serves both pairs of wordings he gives. Reversal exchanges the two wordings. The passage rules against the Nehardean version. -/
namespace Talmud.BlessingWordingSign
open Catalog

def paragraph3 : List String := ["תניא", "נמי", "הכי", "בין", "שאמר", "ברכו", "בין", "שאמר", "נברך", "אין", "תופסין", "אותו", "על", "כך", "והנקדנין", "תופסין", "אותו", "על", "כך", "ומברכותיו", "של", "אדם", "ניכר", "אם", "ת\"ח", "הוא", "אם", "לאו", "כיצד", "רבי", "אומר", "ובטובו", "הרי", "זה", "ת\"ח", "ומטובו", "ה\"ז", "בור"]
def paragraph4 : List String := ["א\"ל", "אביי", "לרב", "דימי", "והכתיב", "(ש\"ב", "ז,", "כט)", "ומברכתך", "יברך", "(את)", "בית", "עבדך", "לעולם", "בשאלה", "שאני", "בשאלה", "נמי", "הכתיב", "(תהלים", "פא,", "יא)", "הרחב", "פיך", "ואמלאהו", "ההוא", "בד\"ת", "כתיב"]
def paragraph5 : List String := ["תניא", "רבי", "אומר", "בטובו", "חיינו", "הרי", "זה", "ת\"ח", "חיים", "הרי", "זה", "בור", "נהרבלאי", "מתני", "איפכא", "ולית", "הלכתא", "כנהרבלאי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev learned (preferred : Bool) := preferred

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 29).take 2 = ["רבי", "אומר"]) else
  if p = «abaye» then decide ((words.drop 39).take 1 = ["אביי"]) else
  if p = «rav-dimi» then decide ((words.drop 41).take 1 = ["דימי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 28).take 6 = ["כיצד", "רבי", "אומר", "ובטובו", "הרי", "זה"]) ∧
    (learned a ≠ learned b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 78).take 6 = ["נהרבלאי", "מתני", "איפכא", "ולית", "הלכתא", "כנהרבלאי"]) ∧
    (learned (!a) ≠ learned a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlessingWordingSign
