import VerifiedTalmud.Catalog
/-! 83b:14–15. The flag records that he is wearing the priestly garments. The verse declares purity after atonement. The inference treats the earlier state as impure. -/
namespace Talmud.GarmentsAndAtonement
open Catalog

def paragraph14 : List String := ["בזמן", "שבגדיהם", "עליהם", "כהונתם", "עליהם", "אין", "בגדיהם", "עליהם", "אין", "כהונתם", "עליהם", "והוו", "להו", "זרים", "ואמר", "מר", "זר", "ששימש", "במיתה:"]
def paragraph15 : List String := ["ומחוסר", "כפרה", "מנלן", "אמר", "רב", "הונא", "דאמר", "קרא", "(ויקרא", "יב,", "ח)", "וכפר", "עליה", "הכהן", "וטהרה", "טהרה", "מכלל", "שהיא", "טמאה", "ואמר", "מר", "טמא", "ששימש", "במיתה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev priestly (garments : Bool) := garments
abbrev impureBefore (atoned : Bool) := !atoned

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 24).take 1 = ["הונא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 11 = ["בזמן", "שבגדיהם", "עליהם", "כהונתם", "עליהם", "אין", "בגדיהם", "עליהם", "אין", "כהונתם", "עליהם"]) ∧
    (priestly g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 33).take 5 = ["וטהרה", "טהרה", "מכלל", "שהיא", "טמאה"]) ∧
    (impureBefore a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GarmentsAndAtonement
