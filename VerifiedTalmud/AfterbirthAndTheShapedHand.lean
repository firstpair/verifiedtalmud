import VerifiedTalmud.Catalog
/-! 18a:7–8. The first flag marks that the Sages follow the majority of cases, the second that an offspring was actually seen. An afterbirth is not itself an offspring, but there is no afterbirth without one; following that majority makes the case impure even without a seen offspring. The flags are as before. Her mother is impure as after childbirth, and one does not fear that the hand came from a sealed body that is not an offspring; again the majority decides. -/
namespace Talmud.AfterbirthAndTheShapedHand
open Catalog

def paragraph7 : List String := ["שליא", "דתנן", "שליא", "בבית", "הבית", "טמא", "ולא", "שהשליא", "ולד", "אלא", "שאין", "שליא", "בלא", "ולד", "ר\"ש", "אומר", "נמוק", "הולד", "עד", "שלא", "יצא"]
def paragraph8 : List String := ["חתיכה", "דתנן", "המפלת", "יד", "חתוכה", "ורגל", "חתוכה", "אמו", "טמאה", "לידה", "ואין", "חוששין", "שמא", "מגוף", "אטום", "באת"]

def words : List String := paragraph7 ++ paragraph8
abbrev impureAsBirth (followMajority offspringSeen : Bool) : Bool := offspringSeen || followMajority

theorem textualCase (s : Bool) :
    ((words.drop 6).take 8 = ["ולא", "שהשליא", "ולד", "אלא", "שאין", "שליא", "בלא", "ולד"]) ∧
    (impureAsBirth true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 28).take 9 = ["אמו", "טמאה", "לידה", "ואין", "חוששין", "שמא", "מגוף", "אטום", "באת"]) ∧
    (impureAsBirth true s = true ∧ impureAsBirth false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AfterbirthAndTheShapedHand
