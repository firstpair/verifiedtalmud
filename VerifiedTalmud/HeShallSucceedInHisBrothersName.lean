import VerifiedTalmud.Catalog
/-! 117a:3–4. Her yavam inherits his brother on her word. The first flag is that he married her; the second that the brother is dead by her word. The Torah says he shall succeed in his brother’s name, and he has succeeded. The first flag is that he married her; the second that the brother is dead by her word. -/
namespace Talmud.HeShallSucceedInHisBrothersName
open Catalog

def paragraph3 : List String := ["גמ׳", "אמר", "רב", "חסדא", "נתייבמה", "יבמה", "נכנס", "לנחלה", "על", "פיה", "הם", "דרשו", "מדרש", "כתובה", "אנו", "לא", "נדרוש", "מדרש", "תורה"]
def paragraph4 : List String := ["(דברים", "כה,", "ו)", "יקום", "על", "שם", "אחיו", "אמר", "רחמנא", "והרי", "קם"]

def words : List String := paragraph3 ++ paragraph4
abbrev inherits (leviratedOnHerWord : Bool) : Bool := leviratedOnHerWord
abbrev succeeds (married deadBrother : Bool) : Bool := married && deadBrother

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 6 = ["נתייבמה", "יבמה", "נכנס", "לנחלה", "על", "פיה"]) ∧
    (succeeds true true = true ∧ succeeds false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 22).take 8 = ["יקום", "על", "שם", "אחיו", "אמר", "רחמנא", "והרי", "קם"]) ∧
    (succeeds m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HeShallSucceedInHisBrothersName
