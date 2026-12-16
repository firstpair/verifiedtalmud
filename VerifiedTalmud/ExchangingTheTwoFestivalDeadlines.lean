import VerifiedTalmud.Catalog
/-! 57b:1. In the first stipulation begun on 57a the benefit deadline is Passover and the visit deadline Sukkot. A visit between them triggers the earlier prohibition. Now an early visit activates the longer benefit prohibition. Benefit between the Festivals distinguishes this version from the first. -/
namespace Talmud.ExchangingTheTwoFestivalDeadlines
open Catalog

def words : List String := ["לאחר", "הפסח", "בבל", "יחל", "שאת", "נהנית", "לי", "עד", "החג", "אם", "הולכת", "את", "לבית", "אביך", "עד", "הפסח", "הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "החג", "ומותרת", "לילך", "אחר", "הפסח:"]

abbrev breach754 (benefit visit benefitEnd visitEnd : Nat) := benefit < benefitEnd ∧ visit < visitEnd

theorem textualCase (b p v s : Nat) :
    ((words.drop 0).take 4 = ["לאחר", "הפסח", "בבל", "יחל"]) ∧
    (b < p → p ≤ v → v < s → breach754 b v p s ∧ ¬ breach754 b v s p) := by
  refine ⟨by decide, ?_⟩
  unfold breach754
  omega

theorem consequence (b p v s : Nat) :
    ((words.drop 16).take 11 = ["הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "החג", "ומותרת", "לילך", "אחר", "הפסח:"]) ∧
    (v < p → p ≤ b → b < s → breach754 b v s p ∧ ¬ breach754 b v p s) := by
  refine ⟨by decide, ?_⟩
  unfold breach754
  omega

end Talmud.ExchangingTheTwoFestivalDeadlines
