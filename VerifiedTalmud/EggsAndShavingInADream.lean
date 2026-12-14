import VerifiedTalmud.Catalog
/-! 57a:11–12. The first flag marks seeing eggs, the second that they broke. Whole eggs leave the request pending; broken eggs mean it is granted. The value counts the beneficiaries’ circles: shaving the head is good for him (1); head and beard, for him and his whole family (2). -/
namespace Talmud.EggsAndShavingInADream
open Catalog

def paragraph11 : List String := ["הרואה", "תרנגול", "בחלום", "יצפה", "לבן", "זכר", "תרנגולים", "יצפה", "לבנים", "זכרים", "תרנגולת", "יצפה", "לתרביצה", "נאה", "וגילה", "הרואה", "ביצים", "בחלום", "תלויה", "בקשתו", "נשתברו", "נעשית", "בקשתו", "וכן", "אגוזים", "וכן", "קשואים", "וכן", "כל", "כלי", "זכוכית", "וכן", "כל", "הנשברים", "כאלו"]
def paragraph12 : List String := ["הנכנס", "לכרך", "נעשו", "לו", "חפציו", "שנאמר", "(תהלים", "קז,", "ל)", "וינחם", "אל", "מחוז", "חפצם", "המגלח", "ראשו", "בחלום", "סימן", "יפה", "לו", "ראשו", "וזקנו", "לו", "ולכל", "משפחתו"]

def words : List String := paragraph11 ++ paragraph12
abbrev requestGranted (seesEggs broken : Bool) := seesEggs && broken
abbrev goodOmenFor (head beard : Bool) : Nat := if head && beard then 2 else if head then 1 else 0

theorem textualCase (b : Bool) :
    ((words.drop 15).take 8 = ["הרואה", "ביצים", "בחלום", "תלויה", "בקשתו", "נשתברו", "נעשית", "בקשתו"]) ∧
    (requestGranted true true = true ∧ requestGranted true false = false ∧ requestGranted false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 54).take 5 = ["ראשו", "וזקנו", "לו", "ולכל", "משפחתו"]) ∧
    (goodOmenFor true true = 2 ∧ goodOmenFor true false = 1 ∧ goodOmenFor false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggsAndShavingInADream
