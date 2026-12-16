import VerifiedTalmud.Catalog
/-! 63b:24. Count testimony to appointment separately from testimony to receipt and tearing. Two repeated people still fill four witness positions. For any two pairs the number of distinct members plus the number counted twice is four. This is a counting identity, not an additional ruling on partial overlap. -/
namespace Talmud.TwoWitnessPairsWithRepeatedMembers
open Catalog

def words : List String := ["מתני׳", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "צריכה", "שתי", "כיתי", "עדים", "שנים", "שאומרי'", "בפנינו", "אמרה", "ושני'", "שאומרים", "בפנינו", "קבל", "וקרע", "אפי'", "הן", "הראשוני'", "והן", "האחרוני'"]

abbrev distinct106 (overlap : Nat) := 2 + (2 - overlap)

theorem textualCase (o : Nat) :
    ((words.drop 6).take 4 = ["צריכה", "שתי", "כיתי", "עדים"] ∧
     (words.drop 10).take 4 = ["שנים", "שאומרי'", "בפנינו", "אמרה"] ∧
     (words.drop 14).take 5 = ["ושני'", "שאומרים", "בפנינו", "קבל", "וקרע"] ∧
     (words.drop 19).take 5 = ["אפי'", "הן", "הראשוני'", "והן", "האחרוני'"]) ∧
    (o ≤ 2 → (distinct106 o = 2 ↔ o = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold distinct106
  omega

theorem consequence (o : Nat) :
    ((words.drop 7).take 3 = ["שתי", "כיתי", "עדים"] ∧
     (words.drop 19).take 5 = ["אפי'", "הן", "הראשוני'", "והן", "האחרוני'"]) ∧
    (o ≤ 2 → distinct106 o + o = 4 ∧ 2 ≤ distinct106 o) := by
  refine ⟨by decide, ?_⟩
  unfold distinct106
  omega

end Talmud.TwoWitnessPairsWithRepeatedMembers
