import VerifiedTalmud.Catalog
/-! 36a:10. The flags mark that the fruit is fit for sowing and that the ruling follows Rabbi Shimon. On his reading of “all the produce of your seed” only produce people take out for sowing is tithed. ר"ש is taken as Rabbi Shimon bar Yoḥai. The flags mark that on the etrog he follows the Rabbis and that the etrog is unripe. Then the unripe etrog is fit. -/
namespace Talmud.ShimonOnTithingWhatIsSown
open Catalog

def words : List String := ["אי", "נמי", "עד", "כאן", "לא", "קאמר", "ר\"ש", "התם", "אלא", "דכתיב", "(דברים", "יד,", "כב)", "עשר", "תעשר", "את", "כל", "תבואת", "זרעך", "כדרך", "שבני", "אדם", "מוציאין", "לזריעה", "אבל", "הכא", "כרבנן", "סבירא", "ליה"]

abbrev titheDue (fitForSowing shimonView : Bool) : Bool := !shimonView || fitForSowing
abbrev unripeEtrogFit (followsRabbis unripe : Bool) : Bool := followsRabbis || !unripe

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["כדרך", "שבני", "אדם", "מוציאין", "לזריעה"]) ∧
    (titheDue f s = false ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 5 = ["אבל", "הכא", "כרבנן", "סבירא", "ליה"]) ∧
    (unripeEtrogFit true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShimonOnTithingWhatIsSown
