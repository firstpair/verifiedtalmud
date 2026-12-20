import VerifiedTalmud.Catalog
/-! 111b:9, 111b:10, 111b:22. The two explanations point to different facts, a still unfulfilled duty and the presence of an adult widow subject to it. If only one fact holds, a rule grounded on it alone would not determine the other case. Measure time until each participant reaches majority, using zero for an adult. If the woman is already an adult, only his remaining time determines when both have reached majority. In this reply seclusion is evidence subject to familiarity. The continuation invokes hesitation with the brother’s widow as a difference from a prior betrothal. -/
namespace Talmud.TwoRulingsAndTwoWaitingPeriods
open Catalog

def paragraph9 : List String := ["ואי", "אשמעינן", "בהא", "משום", "דגדולה", "רמיא", "קמיה", "אבל", "אידך", "לא", "צריכא:"]
def paragraph10 : List String := ["מתני׳", "יבם", "קטן", "שבא", "על", "יבמה", "קטנה", "יגדלו", "זה", "עם", "זה", "בא", "על", "יבמה", "גדולה", "תגדלנו"]
def paragraph22 : List String := ["רבה", "אמר", "אפי'", "תימא", "ר'", "יוסי", "עד", "כאן", "לא", "קאמר", "ר'", "יוסי", "התם", "אלא", "בארוסתו", "דגיס", "בה", "אבל", "אשת", "אחיו"]
def context111bp7 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אלעזר", "וכן", "אמר", "רבי", "אלעזר", "הלכה", "כרבי", "אלעזר"]
def context111bp8 : List String := ["וצריכא", "דאי", "איתמר", "בהא", "קמייתא", "בהך", "קאמר", "שמואל", "הלכה", "כרבי", "אליעזר", "משום", "דלא", "קיים", "מצות", "ייבום", "אבל", "בהא", "דאיקיים", "מצות", "ייבום", "אימא", "תרוייהו", "לפקו", "בגט"]
def context112ap1 : List String := ["מיבזז", "בזיז", "מינה"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph22

def timeTogether (his hers : Nat) := max his hers
def inferImmediately (secluded familiar : Bool) := secluded && familiar

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context111bp7.drop 4).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context111bp7.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 2 = ["רבה", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 3 = ["יוסי", "עד", "כאן"]) else
  false

theorem rulingsNeeded (unfulfilled adultBound : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context111bp8.drop 11).take 5 = ["משום", "דלא", "קיים", "מצות", "ייבום"] ∧
     (words.drop 3).take 4 = ["משום", "דגדולה", "רמיא", "קמיה"]) ∧
    ((unfulfilled || adultBound) = true ∧ (unfulfilled && adultBound) = false ↔ unfulfilled ≠ adultBound) := by
  refine ⟨by decide, ?_⟩
  cases unfulfilled <;> cases adultBound <;> decide

theorem bothGrowUp (h w : Nat) :
    ((words.drop 18).take 9 = ["יגדלו", "זה", "עם", "זה", "בא", "על", "יבמה", "גדולה", "תגדלנו"]) ∧
    (timeTogether h 0 = h ∧ (timeTogether h w = h ↔ w ≤ h)) := by
  refine ⟨by decide, ?_⟩
  unfold timeTogether
  omega

theorem familiarity (secluded : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context112ap1.drop 0).take 3 = ["מיבזז", "בזיז", "מינה"] ∧
     (words.drop 41).take 6 = ["בארוסתו", "דגיס", "בה", "אבל", "אשת", "אחיו"]) ∧
    (inferImmediately secluded true ≠ inferImmediately secluded false ↔ secluded = true) := by
  refine ⟨by decide, ?_⟩
  cases secluded <;> decide

end Talmud.TwoRulingsAndTwoWaitingPeriods
