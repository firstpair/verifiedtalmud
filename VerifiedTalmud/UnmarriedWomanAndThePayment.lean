import VerifiedTalmud.Catalog
/-! 29b:24–25. The first flag follows Rabbi Elazar, the second records intercourse for the sake of marriage. The first flag marks a woman who was a zona from the start, the second that he said “Here you are” as a harlot’s fee. Like the widow and the High Priest, it is forbidden only once the condition is met. -/
namespace Talmud.UnmarriedWomanAndThePayment
open Catalog

def paragraph24 : List String := ["ולרבא", "מאי", "שנא", "דקתני", "כגון", "אלמנה", "לכ\"ג", "דומיא", "דאלמנה", "מה", "אלמנה", "לא", "לקי", "עד", "דמתרי", "בה", "אף", "זונה", "עד", "דאמר", "הא", "לך"]
def paragraph25 : List String := ["לאפוקי", "מדרבי", "אלעזר", "דאמר", "רבי", "אלעזר", "פנוי", "הבא", "על", "הפנויה", "שלא", "לשם", "אישות", "עשאה", "זונה", "אבל", "היכא", "דזונה", "מעיקרא", "ה\"נ", "דאסור"]

def words : List String := paragraph24 ++ paragraph25
abbrev madeZona (elazarView forMarriage : Bool) := elazarView && !forMarriage
abbrev paymentForbidden (zonaFromStart saidHereYouAre : Bool) := zonaFromStart || saidHereYouAre

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ולרבא", "מאי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 25).take 4 = ["דאמר", "רבי", "אלעזר", "פנוי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 28).take 9 = ["פנוי", "הבא", "על", "הפנויה", "שלא", "לשם", "אישות", "עשאה", "זונה"]) ∧
    (madeZona true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 18).take 4 = ["עד", "דאמר", "הא", "לך"]) ∧
    (paymentForbidden false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UnmarriedWomanAndThePayment
