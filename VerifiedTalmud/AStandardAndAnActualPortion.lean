import VerifiedTalmud.Catalog
/-! 7a:9, 7a:10. In the first reply to the objection to Abaye, take the actual presence of an unseparated priestly portion as the relevant feature. A standard of handling alone does not supply that feature. Test this reply independently of the next. The alternative reply treats the retrospective period itself as exceptional. Test this separately while allowing the inference only for a source whose definite contact would affect the ordinary food under discussion. -/
namespace Talmud.AStandardAndAnActualPortion
open Catalog

def paragraph9 : List String := ["התם", "לא", "פתיכא", "בהו", "תרומה", "הכא", "פתיכא", "בהו", "תרומה"]
def paragraph10 : List String := ["ואיבעית", "אימא", "הנח", "מעת", "לעת", "דרבנן"]
def context7ap6 : List String := ["אמר", "אביי", "כל", "שודאי", "מטמא", "חולין", "גזרו", "על", "ספקו", "משום", "חולין", "הטבולין", "לחלה", "והאי", "טבול", "יום", "כיון", "דלא", "מטמא", "ודאי", "חולין", "לא", "גזרו", "עליו", "משום", "חולין", "הטבולין", "לחלה"]
def context7ap8 : List String := ["דאמר", "מר", "קבלה", "מיניה", "רב", "שמואל", "בר", "רב", "יצחק", "בחולין", "שנעשו", "על", "טהרת", "קדש", "ולא", "בחולין", "שנעשו", "על", "טהרת", "תרומה"]
def context7ap7 : List String := ["והא", "מעת", "לעת", "שבנדה", "דודאי", "מטמא", "חולין", "ולא", "גזרו", "על", "ספקה", "משום", "חולין", "הטבולין", "לחלה"]
def words : List String := paragraph9 ++ paragraph10

def decree (definite ordinaryTarget rabbinic : Bool) := definite && ordinaryTarget && !rabbinic

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context7ap6.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((context7ap8.drop 4).take 5 = ["רב", "שמואל", "בר", "רב", "יצחק"]) else
  false

theorem contents (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 0).take 9 = ["התם", "לא", "פתיכא", "בהו", "תרומה", "הכא", "פתיכא", "בהו", "תרומה"]) ∧
    (decree d true false ≠ decree d false false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem otherReply (d t : Bool) :
    (inPassage «abaye» = true ∧
     (context7ap7.drop 0).take 4 = ["והא", "מעת", "לעת", "שבנדה"] ∧
     (words.drop 11).take 4 = ["הנח", "מעת", "לעת", "דרבנן"]) ∧
    (decree d t false ≠ decree d t true ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.AStandardAndAnActualPortion
