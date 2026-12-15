import VerifiedTalmud.Catalog
/-! 90b:4–9. Model Ashi’s alternative by changing the basis of the residual claim. The second wife receives up to the available estate first in both readings. An independent dinar suffices either way. Ashi can posit that dinar despite the silence of the Mishnah. -/
namespace Talmud.AshiOnTheUnstatedDinar
open Catalog

def paragraph4 : List String := ["ושמע", "מינה", "כתובה", "נעשית", "מותר", "לחברתה"]
def paragraph5 : List String := ["ממאי", "מדלא", "קתני", "אם", "יש", "שם", "מותר", "דינר"]
def paragraph6 : List String := ["ושמע", "מינה", "כתובת", "בנין", "דכרין", "לא", "טרפה", "ממשעבדי", "דאי", "סלקא", "דעתין", "טרפה", "ממשעבדי", "ליתו", "בני", "ראשונה", "ולטרפינהו", "לבני", "שניה"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "אשי", "ממאי", "דלמא", "לעולם", "אימא", "לך", "אחת", "בחייו", "ואחת", "במותו", "אין", "להן", "כתובת", "בנין", "דכרין", "ומאי", "קודמין", "לנחלה", "קתני"]
def paragraph8 : List String := ["וכי", "תימא", "יורשי", "הראשונה", "למה", "לי", "איידי", "דתנא", "שניה", "ויורשיה", "תנא", "נמי", "ליורשי", "הראשונה"]
def paragraph9 : List String := ["ודקאמרת", "כתובה", "נעשית", "מותר", "לחברתה", "דלמא", "לעולם", "אימא", "לך", "אין", "כתובה", "נעשית", "מותר", "לחברתה", "והכא", "הוא", "דאיכא", "מותר", "דינר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev priority (sons : Bool) (estate second : Nat) := (min estate second, estate - second, sons)
abbrev qualifies (counts : Bool) (extra contract : Nat) := extra + (if counts then contract else 0) ≥ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 35).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (e s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 4 = ["מתקיף", "לה", "רב", "אשי"] ∧
     (words.drop 51).take 4 = ["ומאי", "קודמין", "לנחלה", "קתני"]) ∧
    ((priority true e s).1 = (priority false e s).1 ∧ (priority true e s).2.1 = (priority false e s).2.1 ∧ priority true e s ≠ priority false e s) := by
  refine ⟨by decide, ?_⟩
  simp [priority]

theorem consequence (e c : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 4 = ["כתובה", "נעשית", "מותר", "לחברתה"] ∧
     (words.drop 83).take 5 = ["והכא", "הוא", "דאיכא", "מותר", "דינר"]) ∧
    ((qualifies true e c ∧ ¬ qualifies false e c) ↔ e = 0 ∧ 0 < c) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies] <;> omega

end Talmud.AshiOnTheUnstatedDinar
