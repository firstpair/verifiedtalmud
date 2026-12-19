import VerifiedTalmud.Catalog
/-! 30a:13–14. After the stated counting requirement attributed to Rabbi Akiva, the first proposal adds the end of the initial week. The reply excludes once-weekly events from this particular enumeration. The first-day question invokes a day-for-day observation. The second reply restricts this count to the greater category. That exclusion is independent of the weekly one. -/
namespace Talmud.TwoAdditionsToTheImmersionCount
open Catalog

def paragraph13 : List String := ["סוף", "שבוע", "קמא", "ליטבלה", "חד", "בשבוע", "לא", "קמיירי"]
def paragraph14 : List String := ["יומא", "קמא", "דאתיא", "לקמן", "ליטבלה", "דילמא", "שומרת", "יום", "כנגד", "יום", "היא", "בזבה", "גדולה", "קמיירי", "בזבה", "קטנה", "לא", "קמיירי"]

def words : List String := paragraph13 ++ paragraph14
def context30ap12 : List String := ["הא", "מני", "ר\"ע", "היא", "דאמר", "בעינן", "ספורים", "בפנינו"]
def inTable (weekly greater : Bool) := !weekly && greater
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context30ap12.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["סוף", "שבוע", "קמא", "ליטבלה"] ∧
     (words.drop 4).take 4 = ["חד", "בשבוע", "לא", "קמיירי"]) ∧
    (inTable true g = false ∧ inTable false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w : Bool) :
    ((words.drop 13).take 6 = ["דילמא", "שומרת", "יום", "כנגד", "יום", "היא"] ∧
     (words.drop 22).take 4 = ["בזבה", "קטנה", "לא", "קמיירי"]) ∧
    (inTable w false = false ∧ (inTable w true = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoAdditionsToTheImmersionCount
