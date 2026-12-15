import VerifiedTalmud.Catalog
/-! 48b:7. Treat consecration power as necessary. Passing the modeled tests alone does not establish validity on every ground. Assume the purpose of circumventing a vow was expressed. Under the broader reading even a casual mention counts without formal stipulation. -/
namespace Talmud.TheWordAnyInTheGiftRule
open Catalog

def words : List String := ["תנן", "אמרו", "חכמים", "כל", "מתנה", "שאינה", "שאם", "הקדישה", "תהא", "מקודשת", "אינה", "מתנה", "כל", "לאיתויי", "מאי", "לאו", "לאתויי", "הא", "מילתא", "דשדיא", "בכיפי", "לא", "לאתויי", "לישנא", "בתראה", "דשמעתיה", "דרבא:"]

abbrev passes (canConsecrate circumvention formal broad : Bool) := canConsecrate && !(circumvention && (formal || broad))

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 1 = ["דרבא:"]) else
  false

theorem textualCase (c f b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 9 = ["כל", "מתנה", "שאינה", "שאם", "הקדישה", "תהא", "מקודשת", "אינה", "מתנה"]) ∧
    (passes false c f b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["כל", "לאיתויי", "מאי"] ∧
     (words.drop 21).take 6 = ["לא", "לאתויי", "לישנא", "בתראה", "דשמעתיה", "דרבא:"]) ∧
    (passes true true f true ≠ passes true true f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheWordAnyInTheGiftRule
