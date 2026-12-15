import VerifiedTalmud.Catalog
/-! 19b:15–16. The flags mark that the Adar immediately precedes Nisan and that the year is a leap year. The Adar before Nisan is short whether or not the year is a leap year. Nisan and Tishrei: one each, two months. Plain Rav Naḥman is taken to be Rav Naḥman bar Ya’akov. -/
namespace Talmud.AdarBeforeNisanIsAlwaysShort
open Catalog

def paragraph15 : List String := ["שלחו", "ליה", "למר", "עוקבא", "אדר", "הסמוך", "לניסן", "לעולם", "חסר"]
def paragraph16 : List String := ["מתיב", "רב", "נחמן", "על", "שני", "חדשים", "מחללין", "את", "השבת", "על", "ניסן", "ועל", "תשרי", "אי", "אמרת", "בשלמא", "זמנין", "מלא", "זמנין", "חסר", "משום", "הכי", "מחללינן"]

def words : List String := paragraph15 ++ paragraph16
abbrev ruledDeficient (precedesNisan leapYear : Bool) : Bool := precedesNisan || (leapYear && precedesNisan)
abbrev shabbatMonths (nisan tishrei : Nat) : Nat := nisan + tishrei

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 2).take 2 = ["למר", "עוקבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["אדר", "הסמוך", "לניסן", "לעולם", "חסר"]) ∧
    (ruledDeficient p l = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (n t : Nat) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 10 = ["על", "שני", "חדשים", "מחללין", "את", "השבת", "על", "ניסן", "ועל", "תשרי"]) ∧
    (n = 1 → t = 1 → shabbatMonths n t = 2) := by
  refine ⟨by decide, ?_⟩
  unfold shabbatMonths
  omega

end Talmud.AdarBeforeNisanIsAlwaysShort
