import VerifiedTalmud.Catalog
/-! 23a:5–6. Though he may not drink it, “his naziriteship” makes the wine his; the second flag marks that verse. On his reading only the hair is sacred; the first flag marks hair. -/
namespace Talmud.NaziriteMayBenefitFromWine
open Catalog

def paragraph5 : List String := ["והרי", "נזיר", "דרחמנא", "אמר", "(במדבר", "ו,", "ד)", "מחרצנים", "ועד", "זג", "לא", "יאכל", "ותנן", "מערבין", "לנזיר", "ביין", "אמר", "מר", "זוטרא", "שאני", "התם", "דאמר", "קרא", "נזרו", "שלו", "יהא"]
def paragraph6 : List String := ["רב", "אשי", "אמר", "(במדבר", "ו,", "ה)", "קדוש", "יהיה", "גדל", "פרע", "שער", "ראשו", "גידולו", "קדוש", "ואין", "דבר", "אחר", "קדוש", "מידי", "ואין", "דבר", "אחר", "כתיב", "אלא", "מחוורתא", "כדמר", "זוטרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayBenefit (eatingBanned verseMakesItHis : Bool) := verseMakesItHis || !eatingBanned
abbrev sacredPart (isHair ashiReading : Bool) := isHair || !ashiReading

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 16).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 7 = ["שאני", "התם", "דאמר", "קרא", "נזרו", "שלו", "יהא"]) ∧
    (mayBenefit true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 38).take 6 = ["גידולו", "קדוש", "ואין", "דבר", "אחר", "קדוש"]) ∧
    (sacredPart h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NaziriteMayBenefitFromWine
