import VerifiedTalmud.Catalog
/-! 72b:28. The baraita requires separate shares. Exchanging one unit of meal offering for one animal portion preserves a numerical total while changing the distribution. The proposed use of the verse requires equality by kind, which implies equality of counts in aggregate. -/
namespace Talmud.SeparateSharesForMealOfferings
open Catalog

def words : List String := ["והאי", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא", "מנין", "שאין", "חולקין", "מנחות", "כנגד", "זבחים"]

abbrev equal221 (meal animal otherMeal otherAnimal : Nat) := meal = otherMeal ∧ animal = otherAnimal

theorem textualCase (m a : Nat) :
    ((words.drop 8).take 6 = ["מנין", "שאין", "חולקין", "מנחות", "כנגד", "זבחים"]) ∧
    (m + 1 + a = m + (a + 1) ∧ ¬ equal221 (m+1) a m (a+1)) := by
  refine ⟨by decide, ?_⟩
  unfold equal221
  omega

theorem consequence (m a n b : Nat) :
    ((words.drop 0).take 8 = ["והאי", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא"]) ∧
    (equal221 m a n b → m + a = n + b) := by
  refine ⟨by decide, ?_⟩
  unfold equal221
  omega

end Talmud.SeparateSharesForMealOfferings
