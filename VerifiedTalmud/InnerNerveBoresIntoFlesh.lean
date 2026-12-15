import VerifiedTalmud.Catalog
/-! 93b:10–11. The inner nerve lies by the bone but bores into the flesh. The first flag says the nerve is the inner one, the second that it bores. Rav Aḥa is the plain rav-aha entry; Rav Kahana is left unnamed until the catalog separates the Rav Kahanas. At the spot where butchers cut the leg open, the outer nerve lies nearest the bone. The first flag says the nerve is the outer one, the second that it is at the butchers’ cut. -/
namespace Talmud.InnerNerveBoresIntoFlesh
open Catalog

def paragraph10 : List String := ["והתניא", "פנימי", "סמוך", "לבשר", "אמר", "רב", "אחא", "אמר", "רב", "כהנא", "איקלודי", "מיקליד"]
def paragraph11 : List String := ["והא", "תניא", "חיצון", "הסמוך", "לעצם", "אמר", "רב", "יהודה", "היכא", "דפרעי", "טבחי"]

def words : List String := paragraph10 ++ paragraph11
abbrev reachesFlesh (innerNerve bores : Bool) : Bool := innerNerve && bores
abbrev outerByBone (outerNerve atButchersCut : Bool) : Bool := outerNerve && atButchersCut

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 4).take 3 = ["אמר", "רב", "אחא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 2 = ["איקלודי", "מיקליד"]) ∧
    (reachesFlesh true true = true ∧ reachesFlesh i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 3 = ["היכא", "דפרעי", "טבחי"]) ∧
    (outerByBone true true = true ∧ outerByBone o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.InnerNerveBoresIntoFlesh
