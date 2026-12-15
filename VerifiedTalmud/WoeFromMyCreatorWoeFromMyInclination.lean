import VerifiedTalmud.Catalog
/-! 61a:12–13. The flag says the view is that Adam was made with two faces. On the tail view the two yods are explained by Rabbi Shimon ben Pazi’s saying. The first flag says he follows his Creator, the second that he follows his inclination; he cannot follow both, so one of them always brings woe. -/
namespace Talmud.WoeFromMyCreatorWoeFromMyInclination
open Catalog

def paragraph12 : List String := ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב", "וייצר", "בשני", "יודי\"ן", "אלא", "למאן", "דאמר", "זנב", "מאי", "וייצר"]
def paragraph13 : List String := ["כדר\"ש", "בן", "פזי", "דאמר", "ר'", "שמעון", "בן", "פזי", "אוי", "לי", "מיוצרי", "אוי", "לי", "מיצרי"]

def words : List String := paragraph12 ++ paragraph13
abbrev twoYodsExplained (twoFaces : Bool) (p : Person) : Bool := twoFaces || decide (p = «rabbi-shimon-b-pazzi»)
abbrev bothWoes (obeysCreator obeysInclination : Bool) : Bool := !obeysCreator || !obeysInclination

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 20).take 3 = ["שמעון", "בן", "פזי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 4).take 4 = ["היינו", "דכתיב", "וייצר", "בשני"]) ∧
    (twoYodsExplained b «rabbi-shimon-b-pazzi» = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 23).take 6 = ["אוי", "לי", "מיוצרי", "אוי", "לי", "מיצרי"]) ∧
    (bothWoes a b = !(a && b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WoeFromMyCreatorWoeFromMyInclination
