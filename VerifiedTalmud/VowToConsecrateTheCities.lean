import VerifiedTalmud.Catalog
/-! 64b:3. The first flag says God delivered the enemy into their hands, the second that Israel vowed. The vow of Numbers 21:2 binds only once the condition is met. The speaker is given as Rav Ḥanin or Rabbi Ḥanina and is left unnamed. To consecrate the cities if the people were delivered into their hand; without the deliverance nothing is owed. -/
namespace Talmud.VowToConsecrateTheCities
open Catalog

def words : List String := ["ואמר", "רב", "חנין", "ואיתימא", "ר'", "חנינא", "מאי", "קראה", "דכתיב", "(במדבר", "כא,", "ב)", "וידר", "ישראל", "נדר", "וגו'"]

abbrev mustConsecrate (delivered vowed : Bool) := delivered && vowed

theorem textualCase (d v : Bool) :
    ((words.drop 6).take 3 = ["מאי", "קראה", "דכתיב"]) ∧
    (mustConsecrate d v = true ↔ d = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 12).take 3 = ["וידר", "ישראל", "נדר"]) ∧
    (mustConsecrate false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VowToConsecrateTheCities
