import VerifiedTalmud.Catalog
/-! 65a:4–5. The flags mark that she had children with the fourth husband and that she claims from the third. He can say he did not divorce her on that understanding, so her claim harms her: “your silence is better than your speech.” The flags mark that she is silent and that the concern of a mistaken divorce is real. Rav Pappa says the court would raise a real concern even if she were silent, so the result does not depend on her silence; rather she has only now become fertile. -/
namespace Talmud.FourthHusbandSilenceIsBetter
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "נישאת", "לרביעי", "והיו", "לה", "בנים", "מהו", "דתיתבעיה", "לשלישי", "אמרינן", "לה", "שתיקותיך", "יפה", "מדיבוריך", "דמצי", "אמר", "לה", "אנא", "אדעתא", "דהכי", "לא", "גרשתיך"]
def paragraph5 : List String := ["מתקיף", "לה", "רב", "פפא", "אי", "איהי", "שתקא", "אנן", "מי", "שתקינן", "נמצא", "גט", "בטל", "ובניה", "ממזרין", "אלא", "אמרינן", "השתא", "הוא", "דברייתא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev claimHurts (childrenWithFourth claimsAgainstThird : Bool) : Bool := childrenWithFourth && claimsAgainstThird
abbrev courtRaisesIt (sheSilent concernReal : Bool) : Bool := concernReal

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 25).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 3 = ["שתיקותיך", "יפה", "מדיבוריך"]) ∧
    (claimHurts c k = true ↔ c = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 27).take 6 = ["אי", "איהי", "שתקא", "אנן", "מי", "שתקינן"]) ∧
    (courtRaisesIt s c = c) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.FourthHusbandSilenceIsBetter
