import VerifiedTalmud.Catalog
/-! 88a:1. Count half-log units of oil. One fill of the proposed vessel at each service gives equal portions and a daily total of three log. For any allocation totaling three log, the two fills fail the prescription exactly when the portions differ. -/
namespace Talmud.TheExtraMeasureForTheHighPriest
open Catalog

def words : List String := ["את", "מי", "אביא", "תחתיו", "אלא", "מדה", "יתירה", "של", "לוג", "ומחצה", "היתה", "שם", "שבו", "היה", "מודד", "לחביתי", "כהן", "גדול", "לוג", "ומחצה", "בבקר", "לוג", "ומחצה", "בין", "הערבים"]

abbrev fills179 (morning afternoon : Nat) := morning = 3 ∧ afternoon = 3

theorem textualCase (m a : Nat) :
    ((words.drop 5).take 5 = ["מדה", "יתירה", "של", "לוג", "ומחצה"] ∧
     (words.drop 18).take 7 = ["לוג", "ומחצה", "בבקר", "לוג", "ומחצה", "בין", "הערבים"]) ∧
    (fills179 m a ↔ m = a ∧ m+a = 6) := by
  refine ⟨by decide, ?_⟩
  unfold fills179
  omega

theorem consequence (m a : Nat) :
    ((words.drop 12).take 6 = ["שבו", "היה", "מודד", "לחביתי", "כהן", "גדול"] ∧
     (words.drop 21).take 4 = ["לוג", "ומחצה", "בין", "הערבים"]) ∧
    (m+a = 6 → (¬ fills179 m a ↔ m ≠ a)) := by
  refine ⟨by decide, ?_⟩
  unfold fills179
  omega

end Talmud.TheExtraMeasureForTheHighPriest
