import VerifiedTalmud.Catalog
/-! 64b:14–15. A true flag marks wording that teaches something further, here a point of ordinary conduct. The flags record the Sabbath and the dislodging of pebbles. Shmuel permits entry in every case. -/
namespace Talmud.FourNightsWording
open Catalog

def paragraph14 : List String := ["ולרב", "למה", "לי", "למיתנא", "ארבע", "לילות", "אורח", "ארעא", "קמ\"ל", "דדרכה", "דביאה", "בלילות", "וללוי", "ליתני", "ארבע", "לילות", "עד", "מוצאי", "שבת", "למה", "לי", "הא", "קמ\"ל", "דשרי", "למבעל", "לכתחלה", "בשבת"]
def paragraph15 : List String := ["כדשמואל", "דאמר", "שמואל", "פרצה", "דחוקה", "מותר", "ליכנס", "בה", "בשבת", "ואע\"פ", "שמשיר", "צרורות"]

def words : List String := paragraph14 ++ paragraph15
abbrev redundant (teachesExtra : Bool) := !teachesExtra
abbrev mayEnter (_sabbath _dislodges : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ולרב"]) else
  if p = «levi-b-sisi» then decide ((words.drop 12).take 1 = ["וללוי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 1 = ["כדשמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["דדרכה", "דביאה", "בלילות"]) ∧
    (redundant t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 6 = ["פרצה", "דחוקה", "מותר", "ליכנס", "בה", "בשבת"]) ∧
    (mayEnter s d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.FourNightsWording
