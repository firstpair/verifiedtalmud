import VerifiedTalmud.Catalog
/-! 105a:12. In the class of underdeveloped produce mentioned here both olives and grapes are susceptible under this view. The school of Hillel rejects susceptibility for either species. The ruling depends only on the school within these four cases. -/
namespace Talmud.UnripeFruitTwoSchools
open Catalog

def words : List String := ["תנן", "התם", "פריצי", "זיתים", "וענבים", "ב\"ש", "מטמאין", "וב\"ה", "מטהרין"]

inductive Fruit where
  | olive | grape
  deriving DecidableEq
inductive School where
  | shammai | hillel
  deriving DecidableEq
def susceptible (s : School) (_fruit : Fruit) := decide (s = .shammai)

theorem textualCase (f : Fruit) :
    ((words.drop 2).take 5 = ["פריצי", "זיתים", "וענבים", "ב\"ש", "מטמאין"]) ∧
    (susceptible .shammai f = true) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (s t : School) (f g : Fruit) :
    ((words.drop 7).take 2 = ["וב\"ה", "מטהרין"]) ∧
    (susceptible s f = susceptible t g ↔ s = t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> simp [susceptible]

end Talmud.UnripeFruitTwoSchools
