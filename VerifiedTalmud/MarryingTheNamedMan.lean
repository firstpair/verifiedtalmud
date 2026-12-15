import VerifiedTalmud.Catalog
/-! 84a:2–3. The first flag marks marrying the named man, the second that she already married. She may not marry; if she married she need not leave. The named man, lest people say they give their wives as gifts; one already married need not leave. -/
namespace Talmud.MarryingTheNamedMan
open Catalog

def paragraph2 : List String := ["ת\"ר", "הרי", "זה", "גיטך", "ע\"מ", "שתנשאי", "לפלוני", "הרי", "זו", "לא", "תנשא", "ואם", "נשאת", "לא", "תצא"]
def paragraph3 : List String := ["מאי", "קאמר", "אמר", "רב", "נחמן", "ה\"ק", "הרי", "זו", "לא", "תנשא", "לו", "שמא", "יאמרו", "נשיהן", "נותנין", "במתנה", "ואם", "נשאת", "לאחר", "לא", "תצא"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbidden (toNamed alreadyMarried : Bool) : Bool := toNamed && !alreadyMarried

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (n m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 8 = ["הרי", "זו", "לא", "תנשא", "ואם", "נשאת", "לא", "תצא"]) ∧
    (forbidden n m = true ↔ n = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 10 = ["הרי", "זו", "לא", "תנשא", "לו", "שמא", "יאמרו", "נשיהן", "נותנין", "במתנה"]) ∧
    (forbidden true false = true ∧ forbidden true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarryingTheNamedMan
