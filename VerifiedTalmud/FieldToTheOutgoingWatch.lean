import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:3–4. The second flag is membership in the watch then serving. 0 stands for the outgoing watch and 1 for the watch on which the Jubilee falls in other cases. -/
namespace Talmud.FieldToTheOutgoingWatch
open Catalog

def paragraph3 : List String := ["אתה", "אומר", "לכהן", "שבאותו", "משמר", "או", "אינו", "אלא", "לכל", "כהן", "שירצה", "כשהוא", "אומר", "(במדבר", "ה,", "ח)", "מלבד", "איל", "הכיפורים", "אשר", "יכפר", "בו", "עליו", "הרי", "בכהן", "שבאותו", "משמר", "הכתוב", "מדבר"]
def paragraph4 : List String := ["שדה", "היוצאה", "לכהנים", "ביובל", "נותנה", "למשמר", "שפגע", "בו", "יובל", "איבעיא", "להו", "פגע", "בו", "בשבת", "מאי", "א\"ר", "חייא", "בר", "אמי", "משמיה", "דחולפנא", "נותנה", "למשמר", "היוצא"]

def words : List String := paragraph3 ++ paragraph4
abbrev eligible (priest inServingWatch : Bool) := priest && inServingWatch
abbrev recipient (jubileeOnShabbat : Bool) : Nat := if jubileeOnShabbat then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((words.drop 45).take 3 = ["חייא", "בר", "אמי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     (words.drop 23).take 6 = ["הרי", "בכהן", "שבאותו", "משמר", "הכתוב", "מדבר"]) ∧
    (eligible true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-hiyya-b-ami» = true ∧
     (words.drop 50).take 3 = ["נותנה", "למשמר", "היוצא"]) ∧
    (recipient true = 0 ∧ recipient false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldToTheOutgoingWatch
