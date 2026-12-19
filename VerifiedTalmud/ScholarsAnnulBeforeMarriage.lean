import VerifiedTalmud.Catalog
/-! 72b:1–2. Annuls. The flag says whether entered; cannot. -/
namespace Talmud.ScholarsAnnulBeforeMarriage
open Catalog

def paragraph1 : List String := ["מתני׳", "דרך", "תלמידי", "חכמים", "עד", "שלא", "היתה", "בתו", "יוצאה", "מאצלו", "אומר", "לה", "כל", "נדרים", "שנדרת", "בתוך", "ביתי", "הרי", "הן", "מופרין", "וכן", "הבעל", "עד", "שלא", "תכנס", "לרשותו", "אומר", "לה", "כל", "נדרים", "שנדרת", "עד", "שלא", "תכנסי", "לרשותי", "הרי", "הן", "מופרין", "שמשתכנס", "לרשותו", "אינו", "יכול", "להפר"]
def paragraph2 : List String := ["גמ׳", "בעי", "רמי", "בר", "חמא", "בעל", "מהו", "שיפר", "בלא", "שמיעה", "(במדבר", "ל,", "ח)", "ושמע", "אישה", "דוקא", "הוא", "או", "לאו", "דוקא", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev annul5368 (entered : Bool) : Bool := !entered

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 45).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 22).take 4 = ["עד", "שלא", "תכנס", "לרשותו"]) ∧
    (annul5368 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 38).take 5 = ["שמשתכנס", "לרשותו", "אינו", "יכול", "להפר"]) ∧
    (annul5368 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScholarsAnnulBeforeMarriage
