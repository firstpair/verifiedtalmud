import VerifiedTalmud.Catalog
/-! 57a:3. Use ordered dates. The object must exist by the time of use. Compare a limit on production with a limit on eating or wearing. Treat the festival boundary as the first moment outside the interval. Fix benefit before Passover. Compare the two versions of the undertaking on opposite sides of the page break. Switching which event gets the earlier deadline matters exactly in the intervening interval. -/
namespace Talmud.PassoverAndThePlaceOfTheDeadline
open Catalog

def words : List String := ["שאת", "עושה", "איני", "אוכל", "עד", "הפסח", "שאת", "עושה", "איני", "מתכסה", "עד", "הפסח", "עשתה", "לפני", "הפסח", "מותר", "לאכול", "ולהתכסות", "אחר", "הפסח", "שאת", "עושה", "עד", "הפסח", "איני", "אוכל", "ושאת", "עושה", "עד", "הפסח", "איני", "מתכסה", "עשתה", "לפני", "הפסח", "אסור", "לאכול", "ולהתכסות", "אחר", "הפסח", "שאת", "נהנית", "לי", "עד", "הפסח", "אם", "הולכת", "את", "לבית", "אביך", "עד", "החג", "הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "הפסח"]
def context57bp1 : List String := ["לאחר", "הפסח", "בבל", "יחל", "שאת", "נהנית", "לי", "עד", "החג", "אם", "הולכת", "את", "לבית", "אביך", "עד", "הפסח", "הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "החג", "ומותרת", "לילך", "אחר", "הפסח:"]


def useBan (limitProduction : Bool) (made useDay passover : Nat) :=
  if limitProduction then made < passover else useDay < passover
def violation (benefited visited beforeVisit beforeBenefit : Nat) : Prop :=
  benefited < beforeBenefit ∧ visited < beforeVisit

theorem attachment (m u p : Nat) :
    ((words.drop 12).take 8 = ["עשתה", "לפני", "הפסח", "מותר", "לאכול", "ולהתכסות", "אחר", "הפסח"] ∧
     (words.drop 32).take 8 = ["עשתה", "לפני", "הפסח", "אסור", "לאכול", "ולהתכסות", "אחר", "הפסח"]) ∧
    (m ≤ u → (useBan true m u p ∧ ¬useBan false m u p ↔ m < p ∧ p ≤ u)) := by
  refine ⟨by decide, ?_⟩
  simp [useBan]

theorem laterVisit (b v p s : Nat) :
    ((context57bp1.drop 0).take 4 = ["לאחר", "הפסח", "בבל", "יחל"] ∧
     (context57bp1.drop 19).take 8 = ["אסורה", "בהנאתו", "עד", "החג", "ומותרת", "לילך", "אחר", "הפסח:"] ∧
     (words.drop 40).take 12 = ["שאת", "נהנית", "לי", "עד", "הפסח", "אם", "הולכת", "את", "לבית", "אביך", "עד", "החג"]) ∧
    (b < p → p < s → (violation b v s p ∧ ¬violation b v p s ↔ p ≤ v ∧ v < s)) := by
  refine ⟨by decide, ?_⟩
  unfold violation
  omega

end Talmud.PassoverAndThePlaceOfTheDeadline
