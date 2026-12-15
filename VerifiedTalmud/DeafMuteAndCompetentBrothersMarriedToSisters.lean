import VerifiedTalmud.Catalog
/-! 114b:3–4. The first flag says her husband died, the second that she is the sister of the surviving brother’s wife. She is released without levirate marriage because she is his wife’s sister. The first flag says the surviving brother is the deaf-mute, the second that his competent brother died. He divorces his own wife with a bill of divorce, and his brother’s wife is forbidden to him forever. -/
namespace Talmud.DeafMuteAndCompetentBrothersMarriedToSisters
open Catalog

def paragraph3 : List String := ["תא", "שמע", "שני", "אחין", "אחד", "פקח", "ואחד", "חרש", "נשואין", "שתי", "אחיות", "פקחות", "מת", "חרש", "בעל", "פקחת", "מה", "יעשה", "פקח", "בעל", "פקחת", "תצא", "משום", "אחות", "אשה"]
def paragraph4 : List String := ["מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "חרש", "בעל", "פקחת", "מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "אסורה", "לעולם"]

def words : List String := paragraph3 ++ paragraph4
abbrev widowLeaves (husbandDied isWifesSister : Bool) : Bool := husbandDied && isWifesSister
abbrev divorceWithGet (survivorDeaf brotherDied : Bool) : Bool := survivorDeaf && brotherDied

theorem textualCase (s : Bool) :
    ((words.drop 21).take 4 = ["תצא", "משום", "אחות", "אשה"]) ∧
    (widowLeaves true s = s ∧ widowLeaves false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 34).take 8 = ["מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "אסורה", "לעולם"]) ∧
    (divorceWithGet true d = d ∧ divorceWithGet false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeafMuteAndCompetentBrothersMarriedToSisters
