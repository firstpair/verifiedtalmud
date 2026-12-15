import VerifiedTalmud.Catalog
/-! 7a:11–13. The first flag marks that the days of matza passed over the vessel, the second that the loaf is moldy. Read “the days of matza were many”, the loaf is presumed matza even though moldy. Rabbah is Rabbah bar Naḥmani. Each day he baked warm loaves and put them on the old ones, making them moldier; the mold counts the days. After n days more than one the mold grows with them. -/
namespace Talmud.MoldyLoafAndTheDaysOfMatza
open Catalog

def paragraph11 : List String := ["שאני", "הכא", "דעיפושה", "מוכיח", "עילויה", "אי", "עיפושה", "מוכיח", "עילויה", "כי", "רבתה", "מצה", "מאי", "הוי", "אמר", "רבה", "לא", "תימא", "שרבתה", "מצה", "אלא", "אימא", "שרבו", "ימי", "מצה", "עילויה"]
def paragraph12 : List String := ["אי", "הכי", "פשיטא", "לא", "צריכא", "דעיפושה", "מרובה", "מהו", "דתימא", "כיון", "דעיפושה", "מרובה", "איגליא", "מילתא", "דודאי", "חמץ", "מעליא", "הוא", "קא", "משמע", "לן"]
def paragraph13 : List String := ["כיון", "שרבו", "ימי", "מצה", "עילויה", "אמרינן", "כל", "יומא", "ויומא", "נהמא", "חמימא", "אפה", "ושדא", "עילויה", "ועפשא", "טפי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev presumedMatza (moreDaysMatza mold : Bool) : Bool := moreDaysMatza || !mold
abbrev moldFromDays (days : Nat) : Nat := days

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 1 = ["רבה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 10 = ["לא", "תימא", "שרבתה", "מצה", "אלא", "אימא", "שרבו", "ימי", "מצה", "עילויה"]) ∧
    (presumedMatza true m = true ∧ presumedMatza false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 53).take 8 = ["כל", "יומא", "ויומא", "נהמא", "חמימא", "אפה", "ושדא", "עילויה"]) ∧
    (n > 1 → moldFromDays n > moldFromDays 1) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [moldFromDays]
  omega

end Talmud.MoldyLoafAndTheDaysOfMatza
