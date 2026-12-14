import VerifiedTalmud.Catalog
/-! 27a:19–21. Rabbi Yoḥanan rules that it is consecrated but is not sacrificed, and it effects substitution. The pair gives (consecrated, offered). Living animals can be rejected permanently: once rejected, a later restoration of fitness does not help. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat, Rabbi Yoḥanan’s student. -/
namespace Talmud.ConsecratedHalfThenTheWhole
open Catalog

def paragraph19 : List String := ["בעי", "ר'", "אלעזר", "בעלי", "חיים", "נדחין", "או", "לא", "א\"ר", "יוחנן", "הרי", "כמה", "שנים", "גדל", "זה", "בינינו", "ולא", "שמע", "הלכה", "זו", "ממני"]
def paragraph20 : List String := ["מכלל", "דר'", "יוחנן", "אמרה", "אין", "דאמר", "ר'", "יוחנן", "בהמה", "של", "שני", "שותפין", "הקדיש", "חציה", "וחזר", "ולקח", "חציה", "והקדישה", "קדושה", "ואינה", "קריבה", "ועושה", "תמורה", "ותמורתה", "כיוצא", "בה"]
def paragraph21 : List String := ["ש\"מ", "תלת", "ש\"מ", "בעלי", "חיים", "נדחין", "וש\"מ", "קדושת", "דמים", "מדחה", "וש\"מ", "יש", "דיחוי", "בדמים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev status (halfConsecratedFirst : Bool) : Bool × Bool := (true, !halfConsecratedFirst)
abbrev permanentlyRejected (rejected restored : Bool) : Bool := rejected

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 5 = ["קדושה", "ואינה", "קריבה", "ועושה", "תמורה"]) ∧
    (status true = (true, false) ∧ status false = (true, true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["בעלי", "חיים", "נדחין"]) ∧
    (permanentlyRejected true r = true ∧ permanentlyRejected false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConsecratedHalfThenTheWhole
