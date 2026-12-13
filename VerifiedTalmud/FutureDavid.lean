import VerifiedTalmud.Catalog
/-! 98b:16. INTERPRETATION The verb in the verse and the two offices of the reply. Do not give the future figure the catalog identity of King David. -/
namespace Talmud.FutureDavid
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עתיד", "הקדוש", "ברוך", "הוא", "להעמיד", "להם", "דוד", "אחר", "שנאמר", "(ירמיהו", "ל,", "ט)", "ועבדו", "את", "ה'", "אלהיהם", "ואת", "דוד", "מלכם", "אשר", "אקים", "להם", "הקים", "לא", "נאמר", "אלא", "אקים"]

inductive Office where | sovereign | deputy deriving DecidableEq
def reads (p : Person) := p = «rav» ∧ words[25]? = words[31]? ∧ words[25]? ≠ words[27]?

theorem future : reads «rav» ∧ words[25]? = some "אקים" := by
  unfold reads; decide

def paired (p : Person) (role : Option Person → Office) :=
  p = «abaye» ∧ role none = .sovereign ∧ role (some «king-david») ≠ role none

theorem subordinate (r : Option Person → Office) (h : paired «abaye» r) :
    r (some «king-david») = .deputy := by
  have ne := h.2.2
  rw [h.2.1] at ne
  cases e : r (some «king-david») <;> grind

theorem consistent : ∃ r, paired «abaye» r ∧ r (some «king-david») = .deputy := by
  exact ⟨fun k => if k.isSome then .deputy else .sovereign,⟨rfl,rfl,by decide⟩,rfl⟩

end Talmud.FutureDavid
