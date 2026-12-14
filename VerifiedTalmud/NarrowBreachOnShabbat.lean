import VerifiedTalmud.Catalog
/-! 6b:2. The flag marks whether pebbles are dislodged on the way in. Compare an entry that dislodges pebbles with one that does not. -/
namespace Talmud.NarrowBreachOnShabbat
open Catalog

def words : List String := ["אי", "כשבעל", "מאי", "קמ\"ל", "קמ\"ל", "דשרי", "למיבעל", "בשבת", "כדשמואל", "דאמר", "שמואל", "פירצה", "דחוקה", "מותר", "ליכנס", "בה", "בשבת", "ואע\"פ", "שמשיר", "צרורות"]

abbrev mayEnter (_dislodges : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 6 = ["פירצה", "דחוקה", "מותר", "ליכנס", "בה", "בשבת"]) ∧
    (mayEnter d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 3 = ["ואע\"פ", "שמשיר", "צרורות"]) ∧
    (mayEnter true = mayEnter false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NarrowBreachOnShabbat
