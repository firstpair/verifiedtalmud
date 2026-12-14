import VerifiedTalmud.Catalog
/-! 28a:2–3. He counts three. This is the third lesson. -/
namespace Talmud.ThreeLessonsOnRejection
open Catalog

def paragraph2 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "שמע", "מינה", "תלת", "שמע", "מינה", "בעלי", "חיים", "נדחים", "וקדושת", "דמים", "נדחה"]
def paragraph3 : List String := ["ודחוי", "מעיקרא", "הוי", "דחוי"]

def words : List String := paragraph2 ++ paragraph3
abbrev lessons : List String := ["בעלי חיים נדחים", "קדושת דמים נדחה", "דחוי מעיקרא הוי דחוי"]
abbrev permanentlyRejected (rejectedAtOutset rejectedLater : Bool) := rejectedAtOutset || rejectedLater

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 3 = ["שמע", "מינה", "תלת"]) ∧
    (lessons.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 17).take 4 = ["ודחוי", "מעיקרא", "הוי", "דחוי"]) ∧
    (permanentlyRejected true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThreeLessonsOnRejection
