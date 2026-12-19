import VerifiedTalmud.Catalog
/-! 44b:17. Rav Anan remembers Shmuel’s opposite outcomes for the sale abroad and the Jubilee field, but interchanging their labels leaves the report true or false together. Rav Yosef infers the second master acquired title and the price does not return. Combining this with exactly one refund fixes the field outcome. -/
namespace Talmud.AnansTwoSales
open Catalog

def words : List String := ["בחדא", "הדרי", "זביני", "ובחדא", "לא", "הדרי", "זביני", "ולא", "ידענא", "הי", "מינייהו"]

def context44bp16 : List String := ["אמר", "רב", "ענן", "שמעית", "מיניה", "דמר", "שמואל", "תרתי", "חדא", "הך", "ואידך", "דאיתמר", "המוכר", "שדהו", "בשנת", "היובל", "עצמה", "רב", "אמר", "מכורה", "ויוצאה", "ושמואל", "אמר", "אינה", "מכורה", "כל", "עיקר"]
def context44bp18 : List String := ["אמר", "רב", "יוסף", "ניחזי", "אנן", "מדתני", "בברייתא", "המוכר", "עבדו", "לחו\"ל", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "שני", "שמע", "מינה", "קנייה", "רבו", "שני", "ולא", "הדרי", "זביני", "וכי", "אמר", "שמואל", "התם", "אינה", "מכורה", "ומעות", "חוזרין"]
def fitsReport (slaveReturn fieldReturn : Bool) :=
  slaveReturn != fieldReturn
def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((context44bp16.drop 0).take 3 = ["אמר", "רב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((context44bp16.drop 5).take 2 = ["דמר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context44bp18.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 11 = ["בחדא", "הדרי", "זביני", "ובחדא", "לא", "הדרי", "זביני", "ולא", "ידענא", "הי", "מינייהו"]) ∧
    (((context44bp18.drop 19).take 6 = ["קנייה", "רבו", "שני", "ולא", "הדרי", "זביני"]) ∧ (fitsReport a b = fitsReport b a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (field : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 7 = ["בחדא", "הדרי", "זביני", "ובחדא", "לא", "הדרי", "זביני"]) ∧
    (((context44bp18.drop 19).take 6 = ["קנייה", "רבו", "שני", "ולא", "הדרי", "זביני"]) ∧ (fitsReport false field = true ↔ field = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases field <;> decide

end Talmud.AnansTwoSales
