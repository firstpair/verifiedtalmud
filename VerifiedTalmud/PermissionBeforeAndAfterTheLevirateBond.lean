import VerifiedTalmud.Catalog
/-! 39b:21–23. In Rava’s reading there was no bond initially. Once the bond arises, doing nothing leaves it unresolved. The flag marks the presence of the bond. Either marriage or ḥalitza addresses the bond. The verse gives marriage priority in the reading offered here. -/
namespace Talmud.PermissionBeforeAndAfterTheLevirateBond
open Catalog

def paragraph21 : List String := ["רבא", "אמר", "אפי'", "תימא", "רבנן", "והכי", "קאמר", "יבמה", "יבא", "עליה", "מצוה", "שבתחלה", "היתה", "בכלל", "היתר", "רצה", "כונסה", "רצה", "אינו", "כונסה"]
def paragraph22 : List String := ["נאסרה", "חזרה", "והותרה", "יכול", "תחזור", "להתירה", "הראשון", "רצה", "כונסה", "רצה", "אינו", "כונסה", "רצה", "אינו", "כונסה"]
def paragraph23 : List String := ["הא", "אגידה", "ביה", "בכדי", "תיפוק", "אלא", "אימא", "רצה", "כונסה", "רצה", "חולץ", "לה", "ת\"ל", "יבמה", "יבא", "עליה", "מצוה"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev unresolved (bond marries releases : Bool) := bond && !marries && !releases
abbrev preferred (bond marries : Bool) := bond && marries

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 5 = ["רצה", "כונסה", "רצה", "אינו", "כונסה"] ∧
     (words.drop 20).take 3 = ["נאסרה", "חזרה", "והותרה"]) ∧
    (unresolved b false false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 42).take 5 = ["רצה", "כונסה", "רצה", "חולץ", "לה"] ∧
     (words.drop 47).take 5 = ["ת\"ל", "יבמה", "יבא", "עליה", "מצוה"]) ∧
    (unresolved true true false = false ∧ unresolved true false true = false ∧ preferred true true = true ∧ preferred true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermissionBeforeAndAfterTheLevirateBond
