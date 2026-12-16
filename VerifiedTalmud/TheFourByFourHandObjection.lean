import VerifiedTalmud.Catalog
/-! 4a:10. The question tests both lifting and placing against a four by four minimum in handbreadths. Either short dimension defeats the proposed test. Under the question’s dimensional premise the hand can fail at either endpoint. Reversing direction preserves the same test. -/
namespace Talmud.TheFourByFourHandObjection
open Catalog

def words : List String := ["פשט", "העני", "את", "ידו:", "אמאי", "חייב", "והא", "בעינן", "עקירה", "והנחה", "מעל", "גבי", "מקום", "ד'", "על", "ד'", "וליכא"]

abbrev place234 (x y : Nat) := 4 ≤ x ∧ 4 ≤ y
abbrev transfer234 (x y u v : Nat) := place234 x y ∧ place234 u v

theorem textualCase (x y u v : Nat) :
    ((words.drop 8).take 8 = ["עקירה", "והנחה", "מעל", "גבי", "מקום", "ד'", "על", "ד'"]) ∧
    (x < 4 ∨ y < 4 → ¬ transfer234 x y u v) := by
  refine ⟨by decide, ?_⟩
  unfold transfer234 place234
  omega

theorem consequence (x y u v : Nat) :
    ((words.drop 0).take 4 = ["פשט", "העני", "את", "ידו:"] ∧
     (words.drop 4).take 2 = ["אמאי", "חייב"] ∧
     (words.drop 16).take 1 = ["וליכא"]) ∧
    (transfer234 x y u v ↔ transfer234 u v x y) := by
  refine ⟨by decide, ?_⟩
  unfold transfer234 place234
  omega

end Talmud.TheFourByFourHandObjection
