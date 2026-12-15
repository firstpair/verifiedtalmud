import VerifiedTalmud.Catalog
/-! 85a:10–11. The first flag marks an animal already slaughtered, the second a minor blemish such as a cataract in the eye. On Rabbi Akiva’s view such slaughtered animals, having ascended, do not descend; the mishna teaches that live ones do descend. A burnt offering that ascended alive to the top of the altar descends, whatever its blemish. -/
namespace Talmud.BlemishedInTheEyeOnTheAltar
open Catalog

def paragraph10 : List String := ["פשיטא", "לעולם", "אחיין", "ובדוקין", "שבעין", "ואליבא", "דר\"ע", "דאמר", "אם", "עלו", "לא", "ירדו"]
def paragraph11 : List String := ["במאי", "אוקימתא", "בפסולין", "אימא", "סיפא", "וכן", "עולה", "שעלתה", "חיה", "לראש", "המזבח", "תרד", "שחטה", "בראש", "המזבח", "יפשיט", "וינתח", "במקומה", "ואי", "פסולה", "בת", "הפשט", "ונתוח", "היא", "(ויקרא", "א,", "ו)", "ונתח", "אותה", "אמר", "רחמנא", "אותה", "כשרה", "ולא", "פסולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev staysUp (slaughtered minorBlemish : Bool) : Bool := slaughtered && minorBlemish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["דר\"ע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["אם", "עלו", "לא", "ירדו"]) ∧
    (staysUp true true = true ∧ staysUp false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 7 = ["וכן", "עולה", "שעלתה", "חיה", "לראש", "המזבח", "תרד"]) ∧
    (staysUp false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BlemishedInTheEyeOnTheAltar
