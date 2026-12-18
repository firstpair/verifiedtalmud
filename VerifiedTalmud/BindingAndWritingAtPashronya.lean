import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.GentileMadeAndBlessing
/-! 42b:1. Join the place name to the end of 42a:23. The aligned attribution is Rav Hinnana son of Rava of Pashronya. The list then names a Torah scroll, phylacteries and mezuzot. Use the aligned account’s conjunction of being obligated and performing the binding commandment. The writing flag concerns the writer’s eligibility under this test alone. -/
namespace Talmud.BindingAndWritingAtPashronya
open Catalog

def words : List String := ["מפשרניא", "ספר", "תורה", "תפילין", "ומזוזות", "שכתבן", "צדוקי", "כותי", "עובד", "כוכבים", "עבד", "אשה", "וקטן", "מומר", "פסולין", "שנאמר", "וקשרתם", "וכתבתם", "כל", "שישנו", "בקשירה", "ישנו", "בכתיבה", "כל", "שאינו", "בקשירה", "אינו", "בכתיבה"]

abbrev prior1683 := Talmud.GentileMadeAndBlessing.paragraph23
abbrev qualifies1683 (bound performs : Bool) := bound && performs

def inPassage (p : Person) : Bool :=
  if p = «rav-hinnana-b-rava-of-pashronya» then decide ((words.drop 0).take 1 = ["מפשרניא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hinnana-b-rava-of-pashronya» = true ∧
     (words.drop 0).take 5 = ["מפשרניא", "ספר", "תורה", "תפילין", "ומזוזות"]) ∧
    (prior1683.drop 8 ++ words.take 1 = ["רב","חיננא","בריה","דרבא","מפשרניא"] ∧ (words.drop 1).take 4 = ["ספר","תורה","תפילין","ומזוזות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b p w : Bool) :
    (inPassage «rav-hinnana-b-rava-of-pashronya» = true ∧
     (words.drop 18).take 10 = ["כל", "שישנו", "בקשירה", "ישנו", "בכתיבה", "כל", "שאינו", "בקשירה", "אינו", "בכתיבה"]) ∧
    (((qualifies1683 b p = true → w = true) ∧ (qualifies1683 b p = false → w = false)) ↔ w = (b && p)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases w <;> decide

end Talmud.BindingAndWritingAtPashronya
