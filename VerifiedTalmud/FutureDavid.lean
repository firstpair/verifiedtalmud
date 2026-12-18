import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 98b:16. INTERPRETATION The verb in the verse and the two offices of the reply. Do not give the future figure the catalog identity of King David. -/
namespace Talmud.FutureDavid
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עתיד", "הקדוש", "ברוך", "הוא", "להעמיד", "להם", "דוד", "אחר", "שנאמר", "(ירמיהו", "ל,", "ט)", "ועבדו", "את", "ה'", "אלהיהם", "ואת", "דוד", "מלכם", "אשר", "אקים", "להם", "הקים", "לא", "נאמר", "אלא", "אקים", "א\"ל", "רב", "פפא", "לאביי", "והכתיב", "(יחזקאל", "לז,", "כה)", "ודוד", "עבדי", "נשיא", "להם", "לעולם", "כגון", "קיסר", "ופלגי", "קיסר"]

inductive Office where | sovereign | deputy deriving DecidableEq
def reads (p : Person) := p = «rav» ∧ words[25]? = words[31]? ∧ words[25]? ≠ words[27]?


def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «jeremiah» then decide ((words.drop 14).take 3 = ["(ירמיהו", "ל,", "ט)"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 2 = ["רב", "פפא"]) else
  if p = «ezekiel» then decide ((words.drop 37).take 3 = ["(יחזקאל", "לז,", "כה)"]) else
  false

theorem future : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «jeremiah» = true) ∧
    (reads «rav» ∧ words[25]? = some "אקים") := by
  refine ⟨by decide, ?_⟩
  unfold reads; decide

def paired (p : Person) (role : Option Person → Office) :=
  p = «abaye» ∧ role none = .sovereign ∧ role (some «king-david») ≠ role none

theorem subordinate (r : Option Person → Office) (h : paired «abaye» r) :
    (participant «rav-pappa» = true ∧
     participant «ezekiel» = true) ∧
    (r (some «king-david») = .deputy) := by
  refine ⟨by decide, ?_⟩
  have ne := h.2.2
  rw [h.2.1] at ne
  cases e : r (some «king-david») <;> grind

theorem consistent : (participant «rav-pappa» = true ∧
     participant «ezekiel» = true) ∧
    (∃ r, paired «abaye» r ∧ r (some «king-david») = .deputy) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun k => if k.isSome then .deputy else .sovereign,⟨rfl,rfl,by decide⟩,rfl⟩

end Talmud.FutureDavid
