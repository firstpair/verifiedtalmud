import VerifiedTalmud.Catalog
/-! 53b:7. 0 is the garbage heap, 1 the dogs, 2 the river. Without a reason to publicize and without benefit, the heap would do. The Sage who threw them into the river (Shmuel, in the preceding paragraph) is not named in this paragraph. To publicize the prohibition, which outweighs any use for the dogs. -/
namespace Talmud.ThrowingClawedBirdsInTheRiver
open Catalog

def words : List String := ["וליחנקינהו", "ולישדינהו", "לאשפה", "וליטעמיך", "נישדינהו", "לכלבים", "אלא", "לפרסומי", "מלתא", "דאיסורא"]

abbrev disposal (publicize useful : Bool) : Nat := if publicize then 2 else if useful then 1 else 0

theorem textualCase  :
    ((words.drop 0).take 3 = ["וליחנקינהו", "ולישדינהו", "לאשפה"]) ∧
    (disposal false false = 0 ∧ disposal false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 6).take 4 = ["אלא", "לפרסומי", "מלתא", "דאיסורא"]) ∧
    (disposal true b = 2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ThrowingClawedBirdsInTheRiver
