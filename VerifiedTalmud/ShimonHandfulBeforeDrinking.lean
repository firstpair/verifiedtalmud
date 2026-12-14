import VerifiedTalmud.Catalog
/-! 19b:3. The first flag says the handful of her meal offering has been sacrificed, the second takes Rabbi Shimon’s view (ר״ש of the baraita, taken as Rabbi Shimon bar Yoḥai). Before the handful is offered she does not drink. He holds that the priest sacrifices her meal offering and only afterward gives her the water to drink. -/
namespace Talmud.ShimonHandfulBeforeDrinking
open Catalog

def words : List String := ["עד", "שלא", "קרב", "הקומץ", "ר\"ש", "לטעמיה", "דאמר", "מקריב", "את", "מנחתה", "ואח\"כ", "משקה"]

abbrev mayDrink (handfulOffered shimonView : Bool) : Bool := handfulOffered || !shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ר\"ש", "לטעמיה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["עד", "שלא", "קרב", "הקומץ"]) ∧
    (mayDrink false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["מקריב", "את", "מנחתה", "ואח\"כ", "משקה"]) ∧
    (mayDrink true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShimonHandfulBeforeDrinking
