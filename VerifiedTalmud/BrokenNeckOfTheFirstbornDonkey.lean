import VerifiedTalmud.Catalog
/-! 10a:12. The first flag marks an intention to eat, the second the rule that a prohibition counts as intent. Rava says no one holds the second, so only an intention to eat makes the meat susceptible to food impurity. The flags are as before. One who breaks its neck intends no eating, and the prohibition is not intent, so the carcass is not susceptible to food impurity. -/
namespace Talmud.BrokenNeckOfTheFirstbornDonkey
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "דכולי", "עלמא", "לא", "אמרינן", "איסורו", "חישובו", "ואי", "דערפיה", "מיערף", "הכי", "נמי"]

abbrev foodImpurity (intendedForEating prohibitionAsIntent : Bool) : Bool := intendedForEating || prohibitionAsIntent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["דכולי", "עלמא", "לא", "אמרינן", "איסורו", "חישובו"]) ∧
    (foodImpurity i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["ואי", "דערפיה", "מיערף", "הכי", "נמי"]) ∧
    (foodImpurity false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrokenNeckOfTheFirstbornDonkey
