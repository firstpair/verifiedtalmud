import VerifiedTalmud.Catalog
/-! 49b:14. The resumed mishnah as explained in the aligned translation compares an olive for Rabbi Yehuda with an egg for Rabbi Meir. Use a common unit and fix all other conditions for return. Both leaven and sacred meat use the same comparison in this explanation. Assume the olive is smaller than the egg. -/
namespace Talmud.ReturningWithSacredMeat
open Catalog

def words : List String := ["וכן", "מי", "שיצא", "וכו':"]

abbrev return202 (amount threshold : Nat) := threshold ≤ amount

theorem textualCase (n olive egg : Nat) :
    ((words.drop 0).take 4 = ["וכן", "מי", "שיצא", "וכו':"]) ∧
    ((return202 n olive ∧ ¬ return202 n egg) ↔ olive ≤ n ∧ n < egg) := by
  refine ⟨by decide, ?_⟩
  unfold return202
  omega

theorem consequence (n olive egg : Nat) :
    ((words.drop 0).take 4 = ["וכן", "מי", "שיצא", "וכו':"]) ∧
    (olive < egg → return202 n egg → return202 n olive) := by
  refine ⟨by decide, ?_⟩
  unfold return202
  omega

end Talmud.ReturningWithSacredMeat
